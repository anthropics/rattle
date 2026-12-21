// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The task in which a declaration's report is made, and when it is run again.

use super::*;

impl TaskCx<'_> {
    /// [`Globals::in_task_with_cost`] with the task's kernel READS added to the group's recorder
    /// (crate::incr) when it returns, or stops at a limit — a task that contributes to a group goes through here,
    /// through [`TaskCx::run_recording`].
    #[expect(
        clippy::disallowed_methods,
        reason = "the task's reads go to the group's recorder, when the task returns and when it stops at a limit. A task that stops on a bug of antt's hands none over: its store is not to be touched"
    )]
    pub(in crate::session) fn in_task_recorded<R: crate::evacuate::Handles>(
        &self,
        during: CaughtDuring,
        cost: &mut TaskCost,
        f: impl for<'v> FnOnce(&antt_terms::eval::Ev<'_, 'v>, &mut antt_terms::value::Store<'v>) -> R,
    ) -> Result<R, TaskStopped> {
        self.task_or_bug(during, cost, |ev, st| {
            // A run that stops at a limit can be followed by a run of the same group that gets a record, with a note on the stop: that it
            // stopped turns on what it went through. (Only the trace is touched after a refusal, which is then raised again.)
            let done = antt_terms::store::catch_resource_limit(|| f(ev, st));
            let listed = (self.recorder).kernel(self.table.digests().in_task(ev), st.reads());
            listed
                .and(done)
                .unwrap_or_else(|limit| std::panic::resume_unwind(Box::new(limit)))
        })
    }

    /// Panics, as an evaluator invariant would, if this session was given a test's fault that
    /// names `declaration` and this place. An empty function outside the crate's test build.
    #[allow(unused_variables)]
    pub(in crate::session) fn fault_here(&self, at: FaultAt, declaration: &str) {
        #[cfg(test)]
        if self.faulted(at, declaration) {
            if at == FaultAt::Once && FIRED.replace(true) {
                return;
            }
            panic!("kernel invariant violated: (a test's fault at {at:?} of `{declaration}`)");
        }
    }

    /// Whether this session was given a test's fault that names `declaration` and this place.
    #[cfg(test)]
    pub(in crate::session) fn faulted(&self, at: FaultAt, declaration: &str) -> bool {
        // (some callers pass the kernel name; a test's fault may name the declaration as written)
        let written = declaration.strip_prefix(self.kernel_prefix);
        (self.fault.0.as_ref()).is_some_and(|f| {
            f.at == at && (f.declaration == declaration || Some(&*f.declaration) == written)
        })
    }

    /// A panic has been caught, and the run goes on: it is put on the session's list. Whoever catches one says so here. The
    /// group's name is filled in when its admission ends ([`Elaborating::admit_declared`]).
    pub(in crate::session) fn caught(&self, during: CaughtDuring, what: &str) {
        self.caught.borrow_mut().push(crate::report::Caught {
            declaration: String::new(),
            during: match self.in_a_trial {
                Some(_) => CaughtDuring::ATrialOfTheUnfoldingHelp,
                None => during,
            },
            what: what.to_string(),
        });
    }

    /// [`Globals::in_task_with_cost`], stopping an unwind that is not a resource limit here, so
    /// that an internal invariant met while elaborating one declaration does not end the run.
    /// Of what the task wrote into the term arena only what its result reaches is kept, and nothing
    /// if it stopped (`crate::evacuate`). Nothing else of the task outlives this call (its store is
    /// dropped on the way out, as after a resource limit; after such a stop `cost` is left at zero).
    /// A limit raised outside the kernel's own catch is raised again. `during`: which run this is, for the list of what was caught.
    #[expect(
        clippy::disallowed_methods,
        reason = "it runs the kernel task and hands the task's reads to nobody: it is on the list itself, so a caller says what becomes of them"
    )]
    fn task_or_bug<R: crate::evacuate::Handles>(
        &self,
        during: CaughtDuring,
        cost: &mut TaskCost,
        f: impl for<'v> FnOnce(&antt_terms::eval::Ev<'_, 'v>, &mut antt_terms::value::Store<'v>) -> R,
    ) -> Result<R, TaskStopped> {
        // (a task that stops leaves the region here, and it is dropped whole with this cell)
        let scratch = std::cell::Cell::new(Some(self.globals.terms().scratch()));
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let kept = |mut r: R| {
                let scratch = scratch.take().expect("taken once, here");
                crate::evacuate::keep_only(self.globals, scratch, &mut r);
                r
            };
            // (a trial run is advice: its tasks stop far sooner than a declaration's own)
            let most = self.in_a_trial.unwrap_or(u64::MAX);
            (self.globals).in_task_with_cost(&mut *cost, |ev, st| {
                st.set_step_ceiling(most);
                kept(f(ev, st))
            })
        }));
        drop(scratch);
        match ran {
            Ok(Ok(r)) => Ok(r),
            // (a task ends early at a limit alone: `Globals::in_task_with_cost`)
            Ok(Err(e)) => match crate::elab::error::LimitMet::of(&e) {
                Some(met) => Err(TaskStopped::Limit(Refusal::of_words(e), met)),
                None => {
                    let what = format!(
                        "a task ended early and at no limit: {}",
                        Refusal::of_words(e).message
                    );
                    *cost = TaskCost::default();
                    self.caught(during, &what);
                    Err(TaskStopped::Bug(what))
                }
            },
            Err(payload) => match bug_sentence(payload) {
                Ok(what) => {
                    *cost = TaskCost::default();
                    self.caught(during, &what);
                    Err(TaskStopped::Bug(what))
                }
                Err(payload) => std::panic::resume_unwind(payload),
            },
        }
    }

    /// Puts what the core has found into words. Under an editor (`note_types`) it records hover types, and runs again without
    /// them if that stops, so that no report turns on whether an editor is watching.
    pub(in crate::session) fn run_recording<T: crate::evacuate::Handles>(
        &self,
        cost: &mut TaskCost,
        span: Span,
        sink: &GiveupSink,
        tk: Toks<'_>,
        task: impl for<'v> Fn(
            &antt_terms::eval::Ev<'_, 'v>,
            &mut antt_terms::value::Store<'v>,
            bool,
        ) -> Built<T>,
    ) -> Built<T> {
        let mut b = self.run_task_once(cost, span, sink, tk, &task);
        // each shown goal's normal form, in a small task of its own, now that the declaration's
        // is over (`crate::elab::NfJob`); then the branch-wise duplicates merged (after, so the
        // jobs' indices hold)
        // (the name as written at `span`, for a test's fault only; `""` where `span` is not of the text)
        let name = (tk.src())
            .get(span.start as usize..span.end as usize)
            .unwrap_or("");
        if self.no_advice && b.result.is_err() {
            b.nf_jobs.retain(|job| job.side.is_none());
        } else {
            self.say_what_the_sides_compute_to(name, &mut b);
            self.point_at_a_mismatch(sink, &task, &mut b);
        }
        let jobs = self.forms_wanted(&mut b);
        let region = self.globals.terms().scratch();
        let broke = self.normal_forms(
            AHolesNormalForm,
            name,
            &mut b.goals,
            jobs,
            &mut Vec::new(),
            &mut Beside::default(),
            false,
        );
        drop(region);
        if let Some((what, hole)) = broke {
            normal_form_broke(&mut b, &what, hole, span, tk);
        }
        self.merge_the_goals(&mut b);
        b.keeps_the_notes_of_what_it_shows();
        self.list_the_lines_supposed(&mut b);
        b
    }
}

impl TaskCx<'_> {
    /// Whether the goals of `b` are only counted. Not in a probe's run, nor where terms wait: which of those get a note goes by what the goals show.
    fn only_counts<T>(&self, b: &Built<T>) -> bool {
