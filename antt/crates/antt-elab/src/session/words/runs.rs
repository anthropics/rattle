













                        "a task ended early and at no limit: {}",
                        "{} the editor shows no types inside this declaration (if it is the first of a `mutual` block, inside the whole block): antt stopped on an internal invariant of its own while recording them ({what}); the declaration elaborates without meeting it and is checked as usual; please report this with the file",
                        crate::report::INTERNAL_NOTE
                        Refusal::of_words(e).message
                    "the editor shows no types inside this declaration (if it is the first of a `mutual` block, inside the whole block): recording them would exceed the resource budget its elaboration alone fits in",
                    ("expected".to_string(), expected),
                    ("found".to_string(), found),
                    ),
                    );
                    *cost = TaskCost::default();
                    *cost = TaskCost::default();
                    .message
                    .prepend(crate::m![said, if follows { "; " } else { ": " }])
                    Err(stopped) => stopped,
                    Err(TaskStopped::Bug(what))
                    Err(TaskStopped::Bug(what))
                    format!(
                    let what = format!(
                    NoteKind::Internal,
                    NoteKind::NoTypesRecorded,
                    Ok(b) => return b,
                    self.caught(during, &what);
                    self.caught(during, &what);
                    span,
                    span,
                ),
                ),
                .and(done)
                .retain(|it| !matches!(it, crate::elab::error::Related::Abstract { .. }));
                .unwrap_or_else(|limit| std::panic::resume_unwind(Box::new(limit)))
                ])
                Box::new([
                crate::evacuate::keep_only(self.globals, scratch, &mut r);
                crate::message::Message::drop_the_hints_on_unfolding,
                Err(payload) => std::panic::resume_unwind(payload),
                kept(f(ev, st))
                let follows = crate::report::begins_with_a_clause(&refusal.message.finding());
                let scratch = scratch.take().expect("taken once, here");
                match self.in_task_recorded(Recording, cost, |ev, st| task(ev, st, true)) {
                None => during,
                None => {
                Ok(what) => {
                r
                refusal
                return;
                Some(_) => CaughtDuring::ATrialOfTheUnfoldingHelp,
                Some(met) => Err(TaskStopped::Limit(Refusal::of_words(e), met)),
                st.set_step_ceiling(most);
                TaskStopped::Bug(what) => Note::new(
                TaskStopped::Limit(..) => Note::new(
                whole.set_left(room);
                || Some(crate::matter::Added::HintsOnUnfoldingDropped { why }),
                }
                }
                };
            && e.cut_short != Some(CutShort::AtACeiling)
            && let Some(met) = (e.limit).or(met.filter(|_| e.cut_short == Some(CutShort::ByALimit)))
            &antt_terms::eval::Ev<'_, 'v>,
            &antt_terms::eval::Ev<'_, 'v>,
            &antt_terms::eval::Ev<'_, 'v>,
            &mut antt_terms::value::Store<'v>,
            &mut antt_terms::value::Store<'v>,
            &mut antt_terms::value::Store<'v>,
            &mut b.goals,
            &mut Beside::default(),
            &mut Vec::new(),
            (!it.print().ends_with(antt_text::print::CUT_MARKER)).then_some(it)
            (_, true) => {}
            (refusal.related)
            (refusal.sides.as_ref()).map(|sides| (&sides.expected, &sides.actual))
            (self.globals).in_task_with_cost(&mut *cost, |ev, st| {
            (true, _) => {
            );
            *cost = TaskCost::default();
            .for_each(|b| b.notes.extend(unrecorded.take()));
            .get(span.start as usize..span.end as usize)
            .unwrap_or("");
            // (a task ends early at a limit alone: `Globals::in_task_with_cost`)
            // (a trial run is advice: its tasks stop far sooner than a declaration's own)
            // (said, so the missing hover types inside it are not a mystery)
            // (the sink is reset by hand: its guards do not restore it when a task unwinds)
            // (the types that the run printed go with it: their room is free again)
            // A run that stops at a limit can be followed by a run of the same group that gets a record, with a note on the stop: that it
            // stopped turns on what it went through. (Only the trace is touched after a refusal, which is then raised again.)
            _ => None,
            _ => refusal.message.append(crate::m![" — ", said]),
            AHolesNormalForm,
            b.goals.iter_mut().for_each(Goal::strip);
            b.nf_jobs.retain(|job| job.side.is_none());
            beneath: pointed.beneath,
            bool,
            bool,
            bool,
            declaration: String::new(),
            drop(task(ev, st, false))
            during: match self.in_a_trial {
            Err(payload) => match bug_sentence(payload) {
            Err(TaskStopped::Limit(_, met)) => Some(met.limit()),
            f.at == at && (f.declaration == declaration || Some(&*f.declaration) == written)
            false => jobs,
            false,
            if at == FaultAt::Once && FIRED.replace(true) {
            if let (Some(whole), Some(room)) = (self.whole_types, room) {
            jobs,
            let done = antt_terms::store::catch_resource_limit(|| f(ev, st));
            let it = it.quoted_whole().unwrap_or(it);
            let kept = |mut r: R| {
            let listed = (self.recorder).kernel(self.table.digests().in_task(ev), st.reads());
            let most = self.in_a_trial.unwrap_or(u64::MAX);
            let recording =
            let room = self.whole_types.as_ref().map(|room| room.left());
            let why = crate::matter::WhyDropped::NoLineCanHelp;
            listed
            name,
            normal_form_broke(&mut b, &what, hole, span, tk);
            Ok(Err(e)) => match crate::elab::error::LimitMet::of(&e) {
            Ok(Ok(r)) => Ok(r),
            panic!("kernel invariant violated: (a test's fault at {at:?} of `{declaration}`)");
            ran.unwrap_or_else(|stopped| stopped_built(stopped, span, sink, tk, cost.steps));
            refusal.message.adding(
            return;
            return;
            return;
            return;
            return;
            self.point_at_a_mismatch(sink, &task, &mut b);
            self.recorder.a_run_stopped_at(met);
            self.say_what_the_sides_compute_to(name, &mut b);
            sides: pair.map(|(expected, found)| {
            sink.at.set(None);
            sink.goals.borrow_mut().clear();
            sink.question.borrow_mut().take();
            true => Vec::new(),
            unrecorded = Some(match recording {
            waits_for: pointed.stuck_on,
            what: what.to_string(),
            }
            }
            }
            })
            }),
            });
            },
            },
            },
            };
        #[cfg(test)]
        &self,
        &self,
        &self,
        &self,
        &self,
        (refusal.related).push(crate::elab::error::Related::RefusedAt {
        (self.fault.0.as_ref()).is_some_and(|f| {
        ) -> Built<T>,
        ) -> Built<T>,
        ) -> Built<T>,
        );
        *sink.question.borrow_mut() = question;
        // (a task that stops leaves the region here, and it is dropped whole with this cell)
        // (as data a half is whole, or the pair is absent)
        // (read plainly: whether the run is made must not hang on how a stuck eliminator is displayed)
        // (some callers pass the kernel name; a test's fault may name the declaration as written)
        // (the name as written at `span`, for a test's fault only; `""` where `span` is not of the text)
        // each shown goal's normal form, in a small task of its own, now that the declaration's
        // is over (`crate::elab::NfJob`); then the branch-wise duplicates merged (after, so the
        // jobs' indices hold)
        // The recorder is told of a limit that ended this run.
        b
        b.goals = one_for_the_cases_alike(dedup_goals(std::mem::take(&mut b.goals)));
        b.keeps_the_notes_of_what_it_shows();
        built
        built: &mut Built<T>,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        drop(region);
        drop(scratch);
        during: CaughtDuring,
        during: CaughtDuring,
        else {
        f: impl for<'v> FnOnce(&antt_terms::eval::Ev<'_, 'v>, &mut antt_terms::value::Store<'v>) -> R,
        f: impl for<'v> FnOnce(&antt_terms::eval::Ev<'_, 'v>, &mut antt_terms::value::Store<'v>) -> R,
        format!("{}{name}", self.kernel_prefix)
        if !says_nothing && !leads {
        if let Err(e) = &built.result
        if let Some((what, hole)) = broke {
        if pointed.for_good {
        if refusal.kind != crate::elab::error::ElabErrorKind::TypeMismatch {
        if self.faulted(at, declaration) {
        if self.no_advice && b.result.is_err() {
        if self.note_types {
        if self.only_counts(b) {
        let (at, question) = (sink.at.get(), sink.question.borrow_mut().take());
        let _ = self.in_task_recorded(ShowingAComparison, &mut cost, |ev, st| {
        let alike = (refusal.sides.as_ref()).is_some_and(|sides| sides.alike_as_quoted);
        let broke = self.normal_forms(
        let built =
        let Err(refusal) = &mut built.result else {
        let holes = b.goals.iter().map(|g| g.span).collect::<Set<_>>().len();
        let jobs = self.forms_wanted(&mut b);
        let jobs = std::mem::take(&mut b.nf_jobs);
        let leads = crate::report::are_long_and_not_computed(&plain, &types);
        let met = match &ran {
        let mut b = self.run_task_once(cost, span, sink, tk, &task);
        let mut cost = TaskCost::default();
        let mut ran = self.in_task_recorded(ItsOwnRun, cost, |ev, st| task(ev, st, false));
        let mut unrecorded = None;
        let name = (tk.src())
        let pair = (pointed.pair).and_then(|(expected, found)| whole(expected).zip(whole(found)));
        let plain = refusal.message.plain().to_string();
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let region = self.globals.terms().scratch();
        let said = crate::report::where_conversion_refused(&pointed);
        let says_nothing = crate::report::says_nothing_of_where_they_differ(&plain, alike);
        let scratch = std::cell::Cell::new(Some(self.globals.terms().scratch()));
        let Some((Some(expected), Some(found))) =
        let Some(pointed) = sink.comparison.pointed.take() else {
        let types = [expected, found].map(|side| side.print().into_text());
        let whole = |it: crate::message::Part| {
        let written = declaration.strip_prefix(self.kernel_prefix);
        match (leads, said.as_slice().is_empty()) {
        match ran {
        match self.in_a_trial.is_some() || self.only_counts(b) && holes == b.goals.len() {
        ran.iter_mut()
        reason = "it runs the kernel task and hands the task's reads to nobody: it is on the list itself, so a caller says what becomes of them"
        reason = "the task's reads go to the group's recorder, when the task returns and when it stops at a limit. A task that stops on a bug of antt's hands none over: its store is not to be touched"
        refusal.lists_as_not_in_scope(pointed.unnamed);
        self.caught.borrow_mut().push(crate::report::Caught {
        self.counts_goals && self.judging_a_probe.is_none() && b.waiting.is_empty()
        self.list_the_lines_supposed(&mut b);
        self.merge_the_goals(&mut b);
        self.task_or_bug(during, cost, |ev, st| {
        sink.at.set(at);
        sink.comparison.point.replace(None);
        sink.comparison.point.replace(Some((refusal.span, types)));
        sink.comparison.pointed.replace(None);
        sink: &GiveupSink,
        sink: &GiveupSink,
        sink: &GiveupSink,
        span: Span,
        span: Span,
        task: &impl for<'v> Fn(
        task: impl for<'v> Fn(
        task: impl for<'v> Fn(
        tk: Toks<'_>,
        tk: Toks<'_>,
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
        }));
        });
        });
        });
        };
        };
        };
        };
        };
    #[allow(unused_variables)]
    #[cfg(test)]
    #[expect(
    #[expect(
    ) -> Built<T> {
    ) -> Built<T> {
    ) -> Result<R, TaskStopped> {
    ) -> Result<R, TaskStopped> {
    ) {
    )]
    )]
    /// (crate::incr) when it returns, or stops at a limit — a task that contributes to a group goes through here,
    /// [`Globals::in_task_with_cost`] with the task's kernel READS added to the group's recorder
    /// [`Globals::in_task_with_cost`], stopping an unwind that is not a resource limit here, so
    /// A declaration is refused for a type mismatch of which the message cannot say where the two types differ: neither could be
    /// A limit raised outside the kernel's own catch is raised again. `during`: which run this is, for the list of what was caught.
    /// A panic has been caught, and the run goes on: it is put on the session's list. Whoever catches one says so here. The
    /// and errors are dropped.
    /// computed, or their texts agree as far as they are printed; or both are long, and then what is heard leads. The task is run once more, and where it comes to make that refusal it has
    /// dropped on the way out, as after a resource limit; after such a stop `cost` is left at zero).
    /// group's name is filled in when its admission ends ([`Elaborating::admit_declared`]).
    /// if it stopped (`crate::evacuate`). Nothing else of the task outlives this call (its store is
    /// message. The first run's position is restored, and the second run's cost, goals
    /// names `declaration` and this place. An empty function outside the crate's test build.
    /// Of what the task wrote into the term arena only what its result reaches is kept, and nothing
    /// Panics, as an evaluator invariant would, if this session was given a test's fault that
    /// Puts what the core has found into words. Under an editor (`note_types`) it records hover types, and runs again without
    /// that an internal invariant met while elaborating one declaration does not end the run.
    /// The jobs for the goals' forms. None in a trial run, or where the goals are only counted, unless a hole has several, which are merged by their forms.
    /// the kernel compare the two types again and listens ([`crate::elab::refused`]). What it heard is added to the
    /// The name the kernel is given for a declaration written `name`.
    /// The one run, or under the editor the recording run and, when that stops, the run without recording.
    /// them if that stops, so that no report turns on whether an editor is watching.
    /// through [`TaskCx::run_recording`].
    /// Whether the goals of `b` are only counted. Not in a probe's run, nor where terms wait: which of those get a note goes by what the goals show.
    /// Whether this session was given a test's fault that names `declaration` and this place.
    fn only_counts<T>(&self, b: &Built<T>) -> bool {
    fn point_at_a_mismatch<T: crate::evacuate::Handles>(
    fn run_task_once<T: crate::evacuate::Handles>(
    fn task_or_bug<R: crate::evacuate::Handles>(
    pub(in crate::session) fn caught(&self, during: CaughtDuring, what: &str) {
    pub(in crate::session) fn fault_here(&self, at: FaultAt, declaration: &str) {
    pub(in crate::session) fn faulted(&self, at: FaultAt, declaration: &str) -> bool {
    pub(in crate::session) fn forms_wanted<T>(&self, b: &mut Built<T>) -> Vec<crate::elab::NfJob> {
    pub(in crate::session) fn in_task_recorded<R: crate::evacuate::Handles>(
    pub(in crate::session) fn kernel_name(&self, name: &str) -> String {
    pub(in crate::session) fn merge_the_goals<T>(&self, b: &mut Built<T>) {
    pub(in crate::session) fn run_recording<T: crate::evacuate::Handles>(
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The task in which a declaration's report is made, and when it is run again.
impl TaskCx<'_> {
impl TaskCx<'_> {
use super::*;
}
}
