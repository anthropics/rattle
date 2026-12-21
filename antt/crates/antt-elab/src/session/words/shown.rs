// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is computed after a task, for goals and refusals to show.

use super::*;
use crate::values::context::Context;
use crate::values::read::{Q, Reader as OfValues, Unfolding};

/// Whether `refusal` is `rw`'s "no occurrence" and its quote of the type may give way to `computed`: neither form shows the endpoint, as far as the prints tell, and the refusal names no call that hides it.
fn may_quote_it_computed(refusal: &ElabError, computed: &crate::message::Part) -> bool {
    use crate::elab::forms::rw::Finding;
    let Some(crate::matter::Matter::ByATactic(by)) = refusal.message.matter() else {
        return false;
    };
    let Some(Finding::NoOccurrenceOfTheEndpoint { what }) = by.as_a() else {
        return false;
    };
    !what.the_whole_shows_the_endpoint
        && what.stands_inside_a_call_of.is_none()
        && !crate::message::antt_syntax::shows(&computed.plain(), &what.endpoint.part().plain())
}

/// About how many bytes longer a term over `spec`'s context would print with each `let`'s name replaced by its value as `context` shows it.
fn bytes_spared<'a>(
    ts: &'a antt_terms::syntax::Terms,
    spec: &crate::elab::NfSpec,
    context: &[crate::report::Entry],
) -> impl Fn(antt_terms::syntax::TmId) -> usize + use<'a> {
    let mut bytes = Map::default();
    for &(value, level) in &spec.lets {
        let name = &spec.names.names[level as usize];
        let line = context.iter().find(|line| line.name == *name);
        let text = line.and_then(|line| line.value.as_ref());
        let own = text.map_or(0, |text| text.glued.len().saturating_sub(name.len()));
        let inner = crate::elab::weighed(ts, value, level, &bytes).1;
        bytes.insert(level, inner.saturating_add(own as u64));
    }
    let (depth, most) = (spec.depth, crate::report::GOAL_CAP as u64);
    move |t| match bytes.is_empty() {
        true => 0,
        false => crate::elab::weighed(ts, t, depth, &bytes).1.min(most) as usize,
    }
}

/// The longest call of which [`what_the_calls_wait_for`] tells, and where the print of a call stops: nested calls are each as long as the form.
const A_CALL_THAT_WAITS: (usize, usize) = (120, 256);

/// What the calls that `term`, a normal form, still shows wait for: "`0 + m` computes no further: `◌+◌` matches on `m`". Of the calls that
/// [`antt_text::show::Term::calls_that_wait`] lists and that stand in `written` too, the text whose normal form it is or the value of a `let` that it names: those have not computed at
/// all, and the reader may have expected them to. Two that wait for different things, of which one waits on a bare variable if any does. `None` if there is none.
///
/// `of_a_goal`: `term` is a goal's, with its computed form if it has one. A call that stands there counts too, unless it waits on a bare variable, as the recursive call that a clause
/// has left does. Where nothing has computed and no call counts, the first is told.
///
/// `kept`: the short calls that are shown as they stand written ([`antt_text::readback::WrittenCall`]), each with what it is stuck on, as texts. Of such
/// a one it says "`le (suc n) m` is stuck on `m`": what waits there may be no match of that function's own.
fn what_the_calls_wait_for(
    term: &antt_text::show::Term,
    (written, of_a_goal): (&[&String], Option<Option<&String>>),
    kept: impl Iterator<Item = (String, String)>,
) -> Option<String> {
    // (Of the first calls alone, more than a print of 4 KiB shows: a long print shows thousands, and most read alike.)
    let (most, cap) = A_CALL_THAT_WAITS;
    let short = move |call: &(String, _)| call.0.len() <= most;
    let calls = term.calls_that_wait((cap, short), |part| {
        let bare = matches!(part.node(part.root()), antt_text::show::Node::Var(..));
        (crate::message::antt_syntax::term(part), bare)
    });
    let matched = (calls.take(1024).flatten()).map(|[(call, _), (function, _), (on, bare)]| {
        let why = format!("computes no further: `{function}` matches on `{on}`");
        (call, why, bare)
    });
    let kept = kept.map(|(call, on)| (call, format!("is stuck on `{on}`"), true));
    let (mut said, mut first) = (Vec::<(String, String, bool)>::new(), None);
    for (call, why, bare) in matched.chain(kept) {
        let one = format!("`{call}` {why}");
        // (no note holds a mark on a name; and nothing is said of a call that is shown unfolded, as an `elim` that shows what it waits on)
        let folds = one.matches(antt_text::show::ENDS_A_FOLD).count();
        let nameless = one.matches('‹').count() > folds
            || call.starts_with("elim ")
            || call.starts_with("(elim ");
        if nameless || said.iter().any(|it| it.1 == why) {
            continue;
        }
        let computed = of_a_goal.flatten().filter(|_| !bare);
        if !(written.iter().copied().chain(computed)).any(|text| text.contains(&call)) {
            first.get_or_insert(one);
        } else if said.len() < 2 || bare {
            said.truncate(1);
            said.push((one, why, bare));
        }
        if said.len() == 2 && said.iter().any(|it| it.2) {
            break;
        }
    }
    match said.is_empty() {
        true => first.filter(|_| of_a_goal == Some(None)),
        false => Some(Vec::from_iter(said.into_iter().map(|it| it.0)).join("; ")),
    }
}

/// A reader whose panic costs the reading alone.
struct Caught<'a, 's>(crate::elab::read_again::ReadsAgain<'a>, &'a TaskCx<'s>);

impl antt_text::copy::Reader for Caught<'_, '_> {
    fn asked(&self, t: antt_terms::syntax::TmId, depth: usize) -> Option<u64> {
        self.0.asked(t, depth)
    }

    fn is_barred(&self, level: u32) -> bool {
        self.0.is_barred(level)
    }

    fn knows_the_instances(&self) -> bool {
        self.0.knows_the_instances()
    }

    fn number(&self, t: antt_terms::syntax::TmId) -> u64 {
        self.0.number(t)
    }

    fn reads(
        &self,
        trial: &antt_text::show::trial::Trial,
        t: antt_terms::syntax::TmId,
        depth: usize,
    ) -> antt_text::copy::Reading {
        let read = std::panic::AssertUnwindSafe(|| self.0.reads(trial, t, depth));
        std::panic::catch_unwind(read).unwrap_or_else(|payload| {
            let what = bug_sentence(payload).unwrap_or_else(|met| std::panic::resume_unwind(met));
            (self.1).caught(
                AHolesNormalForm,
                &format!("while antt read a goal's printed type back: {what}"),
            );
            antt_text::copy::Reading::Untried
        })
    }

    fn settled(&self) -> &antt_text::copy::Settled {
        self.0.settled()
    }
}

/// [`TaskCx::for_a_computed_form`]'s `known`: the forms by what a line passes, and whether a reading ran out of steps, after which no other is begun.
type PassedComputed = std::cell::RefCell<(
    Vec<(crate::ast::Passes, Vec<Vec<antt_terms::syntax::TmId>>)>,
    bool,
)>;

impl TaskCx<'_> {
    /// Puts under each goal, refusal and unsolved blank of `built` the `use` lines that its prints suppose ([`crate::elab::Supposed`]).
    pub(in crate::session) fn list_the_lines_supposed<T>(&self, built: &mut Built<T>) {
        use crate::message::{Part, antt_syntax};
        use crate::report::{lines_needed, to_paste};
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        let hidden = |library: &str| {
            seen.hides_a_library(&Default::default(), library)
                || seen.header_says(crate::elab::OfTheHeader::Declared, library)
        };
        let mut supposed = self.table.supposed();
        let all = supposed.lines(None, hidden);
        for g in &mut built.goals {
            g.uses = lines_needed(&supposed.lines(Some(g.span), hidden), g.prints());
            // (not all that is copied is written)
            let blank = |it: &str| {
                it.split([' ', '(', ')', ',', ';', '}', '⦄'])
                    .any(|it| it == "_")
            };
            g.left_blank = supposed.left_blank(g.span) && g.prints().any(blank);
        }
        let waiting = built.goals.iter_mut().flat_map(|g| &mut g.decides);
        for blank in built.unsolved.iter_mut().chain(waiting) {
            let lines = lines_needed(&all, blank.prints());
            if !lines.is_empty() {
                let before = blank.note.take().map_or(String::new(), |note| note + "; ");
                blank.note = Some(before + &to_paste(&lines));
            }
        }
        let list = |e: &mut ElabError| {
            let parts = (e.message.found().iter()).chain(e.message.advice().unwrap_or_default());
            // (a term is read whole, since a name in it may hold a backtick)
            let prints: Vec<String> = (parts.filter_map(|part| match part {
                Part::Term(it) | Part::Clipped(it, _) => Some(antt_syntax::term(it)),
                _ => None,
            }))
            .collect();
            let words = e.words().into_owned();
            let quoted = words.split('`').skip(1).step_by(2);
            let lines = lines_needed(&all, prints.iter().map(String::as_str).chain(quoted));
            if !lines.is_empty() {
                let added = crate::matter::Added::NamesAsWithTheseLines { lines };
                (e.message).adding(|| Some(added.clone()), |message| added.apply(message));
            }
        };
        if let Err(refusal) = &mut built.result {
            list(refusal);
            refusal.the_others().for_each(list);
        }
    }

    /// `copier`, for a form that was computed in `spec`'s context. What a `use` line passes has computed there too, so it is read back as such forms are: unfolded, as a normal form is shown, and as a computed form is shown. `known`: what has been
    /// read for `spec`.
    fn for_a_computed_form<'r>(
        &'r self,
        copier: antt_text::copy::Copier<'r>,
        (spec, during): (&'r crate::elab::NfSpec, CaughtDuring),
        known: &'r PassedComputed,
    ) -> antt_text::copy::Copier<'r> {
        use antt_terms::syntax::{Ix, Tm};
        let (ts, session) = (self.globals.terms(), self.globals.limits());
        let limits = session.with_max_steps(session.max_steps.min(crate::elab::HEAD_STEPS));
        let read = move |used: &antt_text::copy::Used| {
            let (below, mut made, mut ended) = (spec.depth - used.over, Vec::new(), false);
            let over_the_blocks = |t| {
                ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
                    let i = i.checked_sub(below).ok_or(())?;
                    Ok::<_, ()>(ts.add(Tm::Var(Ix(i + under))))
                })
            };
            let on_values = &mut |r: &mut OfValues<'_, '_>, cx: &Context, until| {
                let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
                let (values, at) = (used.terms.iter(), (cx, seen, spec));
                let values = Vec::from_iter(
                    values.map(|t| r.eval(cx.env, crate::elab::termmap::shifted(ts, *t, 0, below))),
                );
                made.clear();
                ended = (0..3).all(|way| {
                    let read = values.iter().map(|&v| match way {
                        0 => r.quote_in(Q::new(spec.depth).until(until), v, Unfolding::Everything),
                        1 => r.normal_as_shown(at, (None, v), until, (None, None)).0,
                        _ => {
                            let v = (v, antt_text::readback::Stands::Inside);
                            r.computed(at, v, (until, [None; 2]), None).0
                        }
                    });
                    let read = Vec::from_iter(read);
                    let in_time = r.steps() <= until;
                    let read = read
                        .into_iter()
                        .map(over_the_blocks)
                        .collect::<Result<_, _>>();
                    made.extend(read.ok().filter(|_| in_time));
                    in_time
                });
                ended
            };
            if let Err(what) = self.for_a_list(spec, limits, on_values) {
                self.caught(during, &what);
            }
            (made, ended)
        };
        copier.knowing_what_that_computes_to(Box::new(move |used| {
            if used.over > spec.depth || used.terms.iter().all(|t| matches!(ts.get(*t), Tm::Var(_)))
            {
                return Vec::new();
            }
            if let Some(it) = known.borrow().0.iter().find(|it| it.0 == used.passes) {
                return it.1.clone();
            }
            if known.borrow().1 {
                return Vec::new();
            }
            let (made, ended) = read(used);
            let (all, ran_out) = &mut *known.borrow_mut();
            all.push((used.passes.clone(), made.clone()));
            *ran_out = !ended;
            made
        }))
    }

    /// `work` in a small task over `spec`'s context, and the steps that it took. What it reads is recorded, also when it runs out.
    pub(in crate::session) fn in_its_context<R>(
        &self,
        spec: &crate::elab::NfSpec,
        limits: antt_terms::store::Limits,
        mut work: impl FnMut(&mut OfValues<'_, '_>, &Context) -> R,
    ) -> (Result<Result<R, &'static str>, antt_terms::Error>, u64) {
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        let ended =
            crate::values::to_be_shown(seen, limits, |r| r.rebuilt(spec).map(|cx| work(r, &cx)));
        let steps = ended.steps;
        (
            ended.or_broke().map_err(antt_terms::globals::limit_error),
            steps,
        )
    }

    /// The same of work that gets the step count to stop at and says whether it finished. `Err`: the sentence of a check of antt's own that failed.
    pub(in crate::session) fn for_a_list(
        &self,
        spec: &crate::elab::NfSpec,
        limits: antt_terms::store::Limits,
        work: &mut dyn FnMut(&mut OfValues<'_, '_>, &Context, u64) -> bool,
    ) -> Result<(), String> {
        let until = limits.max_steps / 4 * 3;
        let small = || {
            self.in_its_context(spec, limits, |r, cx| work(r, cx, until))
                .0
        };
        let met = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(small)) {
            Ok(Ok(ended)) => (ended != Ok(true)).then_some(Limit::Steps),
            Ok(Err(e)) => Some(e.limit.map_or(Limit::Steps, Limit::of)),
            Err(payload) => match bug_sentence(payload) {
                Ok(what) => return Err(what),
                Err(payload) => std::panic::resume_unwind(payload),
            },
        };
        self.a_list_ended(limits, met);
        Ok(())
    }

    fn a_list_ended(&self, limits: antt_terms::store::Limits, met: Option<Limit>) {
        // (the display's own step budget is the same in every run; what stops at any other limit holds for these limits only)
        use crate::elab::{COMPUTED_GOAL_STEPS, HEAD_STEPS, NF_GOAL_STEPS};
        let own_budget =
            [NF_GOAL_STEPS, COMPUTED_GOAL_STEPS, HEAD_STEPS].contains(&limits.max_steps);
        if let Some(limit) = met.filter(|limit| !(own_budget && *limit == Limit::Steps)) {
            self.recorder.limit_felt(limit);
        }
    }

    /// Fills in [`crate::report::RecordInScope::paths`] of `records`, whose variables `spec` holds ([`crate::elab::NfJob::paths`]).
    fn paths_of_records(
        &self,
        spec: &crate::elab::NfSpec,
        limits: antt_terms::store::Limits,
        records: &mut [crate::report::RecordInScope],
    ) -> Result<(), String> {
        use antt_terms::syntax::Tm;
        let ts = self.globals.terms();
        let Tm::Rec(variables) = ts.get(spec.goal) else {
            return Ok(());
        };
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        self.for_a_list(spec, limits, &mut |r, cx, until| {
            records.iter_mut().enumerate().all(|(k, record)| {
                let Tm::Var(ix) = ts.get(ts.field(variables, k).1) else {
                    return true;
                };
                let x = (
                    r.m.at_index(cx.env, ix.0),
                    cx.types[(spec.depth - 1 - ix.0) as usize],
                );
                record.paths.clear();
                let ended = r.paths_from(seen, x, until, &mut Vec::new(), &mut record.paths);
                // (none: the variable's type could not be had here)
                record.paths_are_whole = ended && !record.paths.is_empty();
                ended
            })
        })
    }

    /// The computed forms of the types that `spec` holds ([`crate::elab::NfJob::fields`], or `lines`), in their order, as far as the steps go. A second reading, with steps of its own and long calls
    /// left alone, takes those that the first did not reach and those in which a long call gave way. `stands`: how the type at each place stands.
    fn types_of_fields<T>(
        &self,
        spec: &crate::elab::NfSpec,
        limits: antt_terms::store::Limits,
        stands: &dyn Fn(usize) -> antt_text::readback::Stands,
        print: &PrintAt<'_, (String, T)>,
    ) -> Result<Vec<(String, T)>, String> {
        let ts = self.globals.terms();
        let antt_terms::syntax::Tm::Rec(types) = ts.get(spec.goal) else {
            return Ok(Vec::new());
        };
        let names: Vec<_> = spec.names.names.iter().map(|s| ts.name(s)).collect();
        let [tried, shortened] = [false, false].map(std::cell::Cell::new);
        // (the forms of the types at `places`, and the places among them at which no long call gave way)
        let read = |looks, places: &[usize]| {
            let (mut made, mut settled) = (Vec::new(), Vec::new());
            let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
            let ran = self.for_a_list(spec, limits, &mut |r, cx, until| {
                (made, settled) = Default::default();
                places.iter().all(|&k| {
                    shortened.set(false);
                    let v = (r.eval(cx.env, ts.field(types, k).1), stands(k));
                    let (t, written) = r.computed((cx, seen, spec), v, (until, looks), None);
                    let in_time = r.steps() <= until;
                    if in_time {
                        made.push((t, spec.place.read.and(&r.reads()), written));
                        settled.extend((!shortened.get()).then_some(k));
                    }
                    in_time
                })
            });
            ran.map(|()| (made, settled))
        };
        let all = Vec::from_iter(0..types.len());
        let (short, settled) = read([Some(&tried), Some(&shortened)], &all)?;
        let is_settled = |k: &usize| settled.binary_search(k).is_ok();
        let again = Vec::from_iter(all.iter().copied().filter(|k| !is_settled(k)));
        if again.is_empty() {
            return Ok(self.printed_in_turn(spec, &names, (short, false), print));
        }
        tried.set(false);
        let mut plain = read([Some(&tried), None], &again)?.0;
        if plain.len() != again.len() && tried.get() {
            plain = read([None, None], &again)?.0;
        }
        let measured = |made: Vec<_>| {
            let texts = self.printed_in_turn(spec, &names, (made.clone(), true), print);
            made.into_iter().zip(texts)
        };
        let (mut short, mut plain) = (measured(short), measured(plain));
        let better = |k| match (short.next(), is_settled(k)) {
            (short, true) => short,
            (short, false) => match (short, plain.next()) {
                (Some(short), Some(plain))
                    if !reads_better(&short.1.0, &plain.1.0, limits.stack) =>
                {
                    Some(plain)
                }
                (short, plain) => short.or(plain),
            },
        };
        let (taken, texts) = all.iter().map_while(better).unzip();
        Ok(match spec.place.opened.is_empty() {
            true => texts,
            false => self.printed_in_turn(spec, &names, (taken, false), print),
        })
    }

    /// The prints of `made`, in their order, up to the first that meets a limit. `calls_stay`: [`crate::elab::Place::calls_stay`].
    fn printed_in_turn<T>(
        &self,
        spec: &crate::elab::NfSpec,
        names: &[antt_terms::syntax::Name],
        (made, calls_stay): (Vec<Computed>, bool),
        print: &PrintAt<'_, T>,
    ) -> Vec<T> {
        let mut texts = Vec::new();
        for (t, read, written) in made {
            let place = crate::elab::Place {
                read,
                written: written.into(),
                calls_stay,
                ..spec.place.of_a_goal(&spec.names)
            };
            match antt_terms::store::catch_resource_limit(|| print(&place, names, t)) {
                Ok(text) => texts.push(text),
                Err(met) => {
                    self.recorder.limit_felt(Limit::of(met.resource));
                    break;
                }
            }
            let hashes = self.table.hashes(self.globals);
            (self.recorder).printed(hashes, self.globals, &self.table.home, t);
        }
        texts
    }

    /// In a build for tests: the audit of the calls in each of `terms`, terms over `spec`'s context, in a task of which nothing is recorded. `read`: the
    /// bodies that count as read where they are printed; `written`: the calls that stand for parts of them. A limit that is met in the audit says nothing of the calls.
    fn audit_the_calls_shown(
        &self,
        declaration: &str,
        (spec, read, written): (
            &crate::elab::NfSpec,
            &crate::elab::BodiesRead,
            &[antt_text::readback::WrittenCall],
        ),
        terms: &[antt_terms::syntax::TmId],
    ) {
        if !SHOWN_CALLS_ARE_AUDITED {
            return;
        }
        let unrecorded = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, &unrecorded);
        #[cfg(test)]
        let wrong = self.faulted(FaultAt::AWrongCallShown, declaration);
        #[cfg(not(test))]
        let (wrong, _) = (false, declaration);
        let call = |t| {
            let mut call =
                seen.call_read(t, &spec.place.symbols, read, written, None, (true, None))?;
            if wrong {
                call.args.swap(0, 1);
            }
            Some(call)
        };
        // (With the table's watch over rows set aside: the audit also asks after eliminators that the print never comes to, in
        // the cases of one that is shown as a call, and what it looks at is recorded nowhere.)
        #[expect(
            clippy::disallowed_methods,
            reason = "a check of test builds alone, which reads, counts and panics: nothing of it is saved"
        )]
        let _ = self.table.with_the_watch_set_aside(|| {
            antt_terms::store::catch_resource_limit(|| {
                let name = |d| seen.name_of_a_definition(d);
                let session = self.globals.limits();
                let limits =
                    session.with_max_steps(session.max_steps.min(crate::elab::NF_GOAL_STEPS));
                let audited = crate::values::to_be_shown(seen, limits, |r| {
                    if let Ok(cx) = r.rebuilt(spec) {
                        let audit =
                            |&t| r.audit_shown_calls((cx.env, spec.depth), (&call, &name), t);
                        terms.iter().for_each(audit);
                    }
                });
                _ = audited.or_broke();
            })
        });
    }

    /// A copier for a text of the declaration that is printed after its task.
    fn copier_after_the_task(
        &self,
        place: &crate::elab::Place,
        by_place: bool,
        during: CaughtDuring,
    ) -> antt_text::copy::Copier<'_> {
        let stack = self.globals.limits().stack;
        let copier = copier_at(self.globals, stack, Reader::At(&self.table.home));
        let copier = match by_place {
            true => copier
                .typing_a_lambda_by_its_place()
                .writing_a_blank_for_a_level_that_is_read_blank_by_blank(),
            false => copier,
        };
        let copier = match during {
            AHolesNormalForm => copier.with_no_plain_copy(),
            _ => copier,
        };
        crate::elab::seen::Seen::new(self.table, self.globals, self.recorder)
            .at_place(copier, place)
    }

    /// Puts the answer to [`CheckOptions::normal_form_of`] among `built`'s entries for the editor: one for each of the first readings of the term.
    fn compute_the_term_asked<T>(&self, built: &mut Built<T>) {
        const MOST_READINGS: usize = 16;
        let jobs = built.nf_jobs.extract_if(.., |job| job.asked.is_some());
        let jobs = Vec::from_iter(jobs.filter_map(|job| Some((job.asked?.info, job.spec))));
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        let Some(asked) = seen.normal_form_of() else {
            return;
        };
        let best = jobs.iter().map(|(info, _)| asked.rank(info.span)).min();
        let mut readings = Vec::new();
        for (info, spec) in jobs {
            if Some(asked.rank(info.span)) == best {
                info.clone().add_reading(&mut readings, (info, spec));
            }
        }
        let more = (readings.len() > MOST_READINGS).then_some(crate::report::CutBy::Display);
        let _region = self.globals.terms().scratch();
        for (_, (info, spec)) in readings.into_iter().take(MOST_READINGS) {
            let made = spec.and_then(|spec| self.for_words().normal_form_asked(spec, asked.how));
            let (kind, ty, cut) =
                made.unwrap_or_else(|why| (crate::elab::InfoKind::NoNormalForm, why, None));
            built.info.push(Info {
                kind,
                ty,
                cut: cut.or(more),
                ..info
            });
        }
    }

    /// The normal form of the term of [`crate::elab::NfJob::asked`], as the fields of an [`Info`] hold it. It has the step limit of a declaration. `Err`: why there is none.
    fn normal_form_asked(
        &self,
        mut spec: crate::elab::NfSpec,
        how: Computing,
    ) -> Result<(crate::elab::InfoKind, String, Option<crate::report::CutBy>), String> {
        use antt_terms::syntax::Tm;
        use antt_text::session::{not_computed, not_printed};
        let (ts, limits) = (self.globals.terms(), self.globals.limits());
        if how.abstract_definitions {
            let defined = spec.lets.iter().chain(&spec.opened).map(|it| it.0);
            let all = symbols_reached(self.globals, defined.chain([spec.goal]).collect(), None);
            let faces = crate::elab::symbols(ts, &all).map(|all| (all, 0));
            spec.assumed.splice(..0, faces);
            spec.place.symbols = all.iter().chain(&*spec.place.symbols).copied().collect();
        }
        // (no `use` lines are listed beside it)
        spec.place.supposes = false;
        let names = Vec::from_iter(spec.names.names.iter().map(|s| ts.name(s)));
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        let (mut head, mut over) = match ts.get(spec.goal) {
            Tm::Rec(both) => (ts.field(both, 0).1, spec.depth),
            _ => (spec.goal, spec.depth),
        };
        loop {
            (head, over) = match ts.get(head) {
                Tm::App(f, _) => (f, over),
                Tm::Var(i) if let Some(it) = spec.lets.iter().find(|it| it.1 + 1 + i.0 == over) => {
                    *it
                }
                _ => break,
            };
        }
        // (the call that heads the term is opened)
        let opened = std::cell::Cell::new(false);
        let may_stay = |d| {
            (!matches!(ts.get(head), Tm::Def(it, _) if it == d) || opened.replace(true))
                && seen.is_a_written_definition(d)
                && seen.can_be_written_here(d)
        };
        let (cap, room) = (crate::report::GOAL_PRINT_CAP, std::cell::Cell::new(0));
        let [is_a_proof, stayed] = [false, false].map(std::cell::Cell::new);
        let small = |first: bool| {
            room.set(4 * cap as u32);
            opened.set(false);
            let read = |r: &mut OfValues<'_, '_>, cx: &Context| {
                room.set(4 * cap as u32);
                opened.set(false);
                let proofs = crate::values::proofs::Proofs::new(&may_stay);
                let [v, ty] = ["0", "1"].map(|k| ts.add(Tm::Proj(spec.goal, ts.name(k))));
                let [v, ty] = [v, ty].map(|t| r.eval(cx.env, t));
                let ty = (r.m.open(ty) != antt_values::Val::STAR).then_some(ty);
                let all = how.proofs || first && proofs.is_one(r, spec.depth, (ty, v));
                is_a_proof.set(all && !how.proofs);
                let within = (Some(&room), (!all).then_some(&proofs));
                let until = limits.max_steps;
                let (t, kept) = r.normal_as_shown((cx, seen, &spec), (ty, v), until, within);
                stayed.set(proofs.a_call_has_stayed());
                (t, kept, spec.place.read.and(&r.reads()))
            };
            let done = self.in_its_context(&spec, limits, read).0;
            if let (Ok(Ok((t, kept, read))), 1..) = (&done, room.get()) {
                self.audit_the_calls_shown("", (&spec, read, kept), &[*t]);
            }
            done
        };
        // (a term that is a proof is computed, if that can be shown whole)
        let small = std::panic::AssertUnwindSafe(|| match small(true) {
            it if is_a_proof.get() && (it.is_err() || room.get() == 0) => small(false),
            it => it,
        });
        let (t, kept, read) = match std::panic::catch_unwind(small) {
            Ok(Ok(made)) => made?,
            Ok(Err(e)) => {
                let e = Refusal::of_words(e);
                return Err(not_computed("its normal form", limits.stack, e).message);
            }
            Err(payload) => {
                let what = bug_sentence(payload).unwrap_or_else(|it| std::panic::resume_unwind(it));
                self.caught(AHolesNormalForm, &what);
                return Err(format!(
                    "antt met an internal error of its own computing it; please report this with the file: {what}"
                ));
            }
        };
        let place = crate::elab::Place {
            read,
            written: kept.into(),
            ..spec.place.of_a_goal(&spec.names)
        };
        let held = match ts.get(spec.goal) {
            Tm::Rec(both) if ts.get(ts.field(both, 1).1) != Tm::Prf => {
                Some(antt_text::copy::Held {
                    term: t,
                    against: ts.field(both, 1).1,
                    over: names.len(),
                })
            }
            _ => None,
        };
        let passed = PassedComputed::default();
        let text = antt_terms::store::catch_resource_limit(|| {
            let copier = self.copier_after_the_task(&place, true, AHolesNormalForm);
            let copier = self.for_a_computed_form(copier, (&spec, AHolesNormalForm), &passed);
            let copier = (copier.with_level_names(spec.level_names.clone()))
                .holding(held.into_iter().collect())
                .with_output_cap(cap);
            let copier = match how.abstract_definitions {
                true => copier.seeing_through_seals(behind_seals(self.globals)),
                false => copier,
            };
            let term = copier.term_of_a_context_leaving_out(&names, spec.names.by_level(), t);
            crate::message::antt_syntax::term(&term)
        });
        let text = text.map_err(|limit| not_printed("its normal form", limit).message)?;
        let is_cut = text.ends_with(antt_text::print::CUT_MARKER) || room.get() == 0;
        let kind = match stayed.get() {
            true => crate::elab::InfoKind::NormalFormButForProofs,
            false => crate::elab::InfoKind::NormalForm,
        };
        Ok((kind, text, is_cut.then_some(crate::report::CutBy::Display)))
    }

    /// For each job, rebuild its goal's context in a small task of its own, on `antt_values`' machine —
    /// a term variable fresh (a `let` too: the type was read back from a value, its `let`s seen
    /// through), a dimension or cofibration variable bound as the kernel binds one, a proof as
    /// `*`, and each face the goal stood under re-assumed at the depth it was assumed at, so the
    /// type is evaluated in the theory the hole was checked in (a type beneath `[φ]` may hold a
    /// system only φ makes exhaustive) — re-evaluate the type there, read it back with everything
    /// unfolded under [`crate::elab::NF_GOAL_STEPS`] (or the session's step limit if smaller; a closed side of a refusal may get more), and
    /// print it by the goal's own names into `Shown.normal` (dropped when it equals the glued
    /// form, or differs from it only in what both leave out); a job that cannot run, or runs out also of a second task that reads back what is shown alone, leaves `normal_note` instead. For a goal's type, a
    /// small task before that one makes [`Goal::computed`] in the same way, a hole's under [`crate::elab::COMPUTED_GOAL_STEPS`]. Returns the
    /// sentence of the first internal invariant of antt's that a job met, if any, with that hole's
    /// place: the callers answer for it ([`normal_form_broke`]). Each normal form that was made is also put into `made`, as a
    /// term, with its job's `goal`. Into `beside` goes what else a normal form's copy tells ([`Beside`]). `every_implicit_written`: in the normal forms' texts nothing is left out. `during`: whose
    /// normal forms these are, for the list of what was caught.
    pub(in crate::session) fn normal_forms(
        &self,
        during: CaughtDuring,
        declaration: &str,
        goals: &mut [Goal],
        jobs: Vec<crate::elab::NfJob>,
        made: &mut Vec<(usize, antt_terms::syntax::TmId)>,
        beside: &mut Beside,
        every_implicit_written: bool,
    ) -> Option<(String, Span)> {
        use crate::elab::ValueOf;
        use crate::elab::read_again::ReadsAgain;
        use antt_terms::syntax::Tm;
        let session = self.globals.limits();
        let limits = session.with_max_steps(session.max_steps.min(crate::elab::NF_GOAL_STEPS));
        // (a print that finds no room says less than a process with more room would, and no key holds that room)
        let no_room = |met: &antt_terms::store::ResourceLimitExceeded| {
            if let limit @ (Limit::Arena | Limit::Memory) = Limit::of(met.resource) {
                self.recorder.limit_felt(limit);
            }
        };
        let seen = crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
        let readings = crate::elab::read_again::Shared::default();
        // (lines are read only while more than half are left)
        let for_lines = || readings.left.get() > crate::elab::read_again::READINGS / 2;
        // (the goals of a hole that has several are merged by their texts, which are the rule's)
        let mut of_the_hole: Map<Span, u32> = Map::default();
        (goals.iter()).for_each(|g| *of_the_hole.entry(g.span).or_default() += 1);
        let is_alone = |g: &Goal| of_the_hole[&g.span] == 1;
        let reader = |job: &crate::elab::NfJob| {
            let re = job
                .reprint
                .as_ref()
                .filter(|_| during == AHolesNormalForm)?;
            goals.get(job.goal).filter(|g| is_alone(g))?;
            let around = re.to_read.as_ref()?.0.clone();
            let at = (re.place.clone(), re.level_names.clone());
            let reader = ReadsAgain::new((seen, &readings), around, at);
            Some((job.goal, Caught(reader, self)))
        };
        let readers: Map<usize, Caught<'_, '_>> = jobs.iter().filter_map(reader).collect();
        let in_hand = std::cell::Cell::new(None);
        let copier_with = |place: &crate::elab::Place, by_place: bool| {
            (self.copier_after_the_task(place, by_place, during)).asking(in_hand.get())
        };
        // (Two forms may put back different arguments. They say the same if the rule prints them alike.)
        let alike_by_the_rule = |prints: &dyn Fn() -> [String; 2]| {
            let reader = in_hand.take();
            let alike = reader.map(|_| antt_terms::store::catch_resource_limit(prints));
            in_hand.set(reader);
            alike.is_some_and(|it| it.inspect_err(no_room).is_ok_and(|[a, b]| a == b))
        };
        // (a goal is read on its own, and was first printed so; a side of a refusal is held against the other)
        let alone =
            matches!(during, AHolesNormalForm) || beside.computed_alone || beside.normal_alone;
        let copier_for = |place: &crate::elab::Place| copier_with(place, alone);
        // (where a printer stops: a goal's record holds more of a text than a message quotes)
        let most = match (beside.computed_alone, alone) {
            (true, _) => crate::report::COMPUTED_PRINT_CAP,
            (false, true) => crate::report::GOAL_PRINT_CAP,
            (false, false) if beside.further => crate::report::MATCHED_PRINT_CAP,
            (false, false) => crate::report::PRINT_CAP,
        };
        let computed_is_shown_whole = |computed: Option<&str>| {
            computed.is_some_and(|form| {
                crate::report::is_whole_within(form, crate::report::WHOLE_IN_TEXT)
            })
        };
        // (the sentence of the first internal invariant a job met, if any, and that hole's place)
        let mut broke: Option<(String, Span)> = None;
        // (the steps of the computed forms so far: of a refusal's terms none is begun once those of eight small tasks are spent)
        let spent = std::cell::Cell::new(0);
        // (a goal's lines have not all been computed: the later goals, which mostly share them, are granted less)
        let mut lines_ran_out = false;
        // (two sides stand at one place, and are to name one term alike)
        let for_both_sides = PassedComputed::default();
        for job in jobs {
            if beside.computed_alone && spent.get() > 8 * limits.max_steps {
                break;
            }
            let Some(g) = goals.get_mut(job.goal) else {
                continue;
            };
            let of_a_hole = job.side.is_none();
            let of_lines = !job.fields.is_empty() || !job.lines.is_empty();
            let reader =
                (readers.get(&job.goal)).filter(|_| of_a_hole && (!of_lines || for_lines()));
            in_hand.set(reader.map(|it| it as &dyn antt_text::copy::Reader));
            let _of_it = of_a_hole.then(|| self.table.printing_a_goal(g.span));
            let Some(shown) = g.goal.as_mut() else {
                continue;
            };
            // metavariables solved after the hole was met are filled in by now: the record's texts that this changes are printed
            // again, by the names and under the cap of the first printing (printing counts no step). If one is too deep to
            // print, the whole record stays: a line goes only because the new texts do not name it
            if let Some(re) = &job.reprint {
                let ts = self.globals.terms();
                let names: Vec<antt_terms::syntax::Name> =
                    re.names.names.iter().map(|s| ts.name(s)).collect();
                let lines = re.lines.as_deref().unwrap_or_default();
                if let Ok((goal, texts, faces)) = antt_terms::store::catch_resource_limit(|| {
                    // (as `Cx::render` told the first printing)
                    // (a face's value, or a line's, may be printed without the `let`s that bind its blanks: `bound_or_plain`, below)
                    let each_text_of = |value: antt_terms::syntax::TmId| {
                        let bound = re.bound.iter().find(|bound| bound.term == value);
                        [Some(value), bound.map(|bound| bound.plain)]
                            .into_iter()
                            .flatten()
                    };
                    let held = (lines.iter())
                        .filter_map(|line| Some((line.value?.0, line.against?)))
                        .flat_map(|(value, against)| each_text_of(value).map(move |t| (t, against)))
                        .chain(
                            (re.faces.iter().flat_map(|face| each_text_of(face.value)))
                                .filter_map(|value| Some((value, re.faces_against?))),
                        )
                        .map(|(term, against)| antt_text::copy::Held {
                            term,
                            against,
                            over: names.len(),
                        })
                        .collect();
                    let copier = copier_for(&re.place.of_a_goal(&re.names))
                        .with_level_names(re.level_names.clone())
                        .with_output_cap(most)
                        .holding(held);
                    // (`depth` is where a text's variables end. A kept value's is its own line, and it is read at the hole under the later variables too, as at the first printing
                    // (`Later` in `live_scope.rs`). A line's type and the goal stand over the whole context, so nothing is later.)
                    let copy = |(t, depth): (antt_terms::syntax::TmId, usize)| {
                        copier.term_of_an_earlier_line(&names, depth, re.names.by_level(), t)
                    };
                    let print = |at| crate::message::antt_syntax::term(&copy(at));
                    // A term in which blanks are bound is printed so only if that text is no worse to paste than the text without the `let`s, which is printed otherwise.
                    // `None`: the text that stands is that text.
                    let bound_or_plain = |(t, depth): (antt_terms::syntax::TmId, usize)| {
                        let Some(bound) = re.bound.iter().find(|bound| bound.term == t) else {
                            return Some(print((t, depth)));
                        };
                        let (text, plain) = (print((t, depth)), print((bound.plain, depth)));
                        if bound_text_is_no_worse(&text, &plain, session.stack) {
                            return Some(text);
                        }
                        (!bound.as_recorded).then_some(plain)
                    };
                    // (a term over the whole context)
                    let whole = |t| bound_or_plain((t, names.len()));
                    let texts: Vec<(Option<String>, Option<String>)> = (lines.iter())
                        .map(|line| {
                            let value = line.value.map(|(t, depth)| (t, depth as usize));
                            (line.ty.and_then(whole), value.and_then(bound_or_plain))
                        })
                        .collect();
                    let faces: Vec<Option<String>> =
                        re.faces.iter().map(|face| whole(face.value)).collect();
                    (re.goal.and_then(whole), texts, faces)
                })
                .inspect_err(no_room)
                {
                    // (what a printed constructor's spelling depends on is a read of the group's)
                    let of_lines = (lines.iter())
                        .flat_map(|line| line.ty.into_iter().chain(line.value.map(|(t, _)| t)));
                    let of_faces = re.faces.iter().map(|face| face.value);
                    let plain = re.bound.iter().map(|bound| bound.plain);
                    for t in (re.goal.into_iter().chain(of_lines).chain(of_faces)).chain(plain) {
                        (self.recorder).printed(
                            self.table.hashes(self.globals),
                            self.globals,
                            &self.table.home,
                            t,
                        );
                    }
                    if let Some(text) = goal {
                        shown.set_glued(text);
                    }
                    for (face, text) in re.faces.iter().zip(faces) {
                        if let Some(text) = text {
                            g.boundary[face.at].term = Some(crate::report::Shown::text(text));
                        }
                    }
                    // A text whose line would be too wide is filled over lines: from a copy of the term, as every display is. The lines
                    // are kept only if that copy reads as the text that stands. (A term in which blanks were bound may stand in the text without its `let`s.)
                    let filled =
                        |(t, depth): (antt_terms::syntax::TmId, u32),
                         against: Option<antt_terms::syntax::TmId>,
                         stands: &str,
                         (room, around): crate::report::Around| {
                            use crate::message::antt_syntax::{lines_filled, term};
                            let plain =
                                (re.bound.iter().find(|bound| bound.term == t)).map(|b| b.plain);
                            let mut each = [Some(t), plain].into_iter().flatten();
                            let held = each.clone().filter_map(|term| {
                                let (against, over) = (against?, names.len());
                                Some(antt_text::copy::Held {
                                    term,
                                    against,
                                    over,
                                })
                            });
                            let lines = antt_terms::store::catch_resource_limit(|| {
                                let copier = copier_for(&re.place.of_a_goal(&re.names))
                                    .with_level_names(re.level_names.clone())
                                    .with_output_cap(most)
                                    .holding(held.collect());
                                each.find_map(|t| {
                                    let by_level = re.names.by_level();
                                    let copy = copier.term_of_an_earlier_line(
                                        &names,
                                        depth as usize,
                                        by_level,
                                        t,
                                    );
                                    (term(&copy) == stands)
                                        .then(|| lines_filled(&copy, room, around))
                                        .flatten()
                                })
                            });
                            lines.inspect_err(no_room).unwrap_or(None)
                        };
                    let whole = names.len() as u32;
                    let anew = (re.faces.iter())
                        .map(|face| (face.at, (face.value, whole), re.faces_against));
                    let as_recorded = re.wide_values.iter().filter_map(|wide| match wide.of {
                        ValueOf::Face(at) => Some((at, wide.value, wide.against)),
                        ValueOf::Line(_) => None,
                    });
                    for (at, value, against) in anew.chain(as_recorded) {
                        let face = &mut g.boundary[at];
                        if face.lines.is_none()
                            && crate::report::face_is_wide(face)
                            && let Some(stands) = &face.term
                        {
                            let around = crate::report::around_a_face(face);
                            face.lines = filled(value, against, &stands.glued, around);
                        }
                    }
                    // (as `Cx::render` lists them: two faces that have come to read alike are listed once)
                    if !re.faces.is_empty() {
                        let mut listed: Vec<crate::report::Face> = Vec::new();
                        for face in std::mem::take(&mut g.boundary) {
                            if !listed.contains(&face) {
                                listed.push(face);
                            }
                        }
                        g.boundary = listed;
                    }
                    if re.lines.is_some() {
                        let mut recorded: Vec<Option<crate::report::Entry>> =
                            std::mem::take(&mut g.context)
                                .into_iter()
                                .map(Some)
                                .collect();
                        for (line, (ty, value)) in lines.iter().zip(texts) {
                            let mut entry = recorded[line.at].take().expect("each line once");
                            if let Some(ty) = ty {
                                // (as `Cx::render` writes a hypothesis)
                                entry.ty = Some(crate::report::Shown::text(match entry.kind {
                                    crate::report::EntryKind::Prf => crate::elab::as_written(&ty),
                                    _ => ty,
                                }));
                            }
                            if let Some(value) = value {
                                entry.fill_in_its_value(value, line.held_a_form);
                            }
                            if line.unnamed {
                                entry.name = "_".to_string();
                                // (a line with no type has only its note to show: `Cx::render`)
                                if entry.ty.is_some() {
                                    entry.note = None;
                                }
                            }
                            g.context.push(entry);
                        }
                    }
                    let now_at = |at: usize| match &re.lines {
                        Some(stay) => stay.iter().position(|line| line.at == at),
                        None => Some(at),
                    };
                    // (A recorded text is replaced only if this printer gives that same text by the rule.)
                    let to_read = re.to_read.iter().flat_map(|it| &it.1);
                    let asks =
                        |at: Option<usize>| reader.is_some() && (at.is_none() || for_lines());
                    for &(at, t) in to_read.take_while(|it| asks(it.0)) {
                        let a_term =
                            |e: &&mut crate::report::Entry| e.kind != crate::report::EntryKind::Prf;
                        let stands = match at {
                            None => Some(&mut *shown),
                            Some(at) => (now_at(at).and_then(|k| g.context.get_mut(k)))
                                .filter(a_term)
                                .and_then(|e| e.ty.as_mut()),
                        };
                        let Some(stands) = stands else { continue };
                        let print = |asks: bool| {
                            let copier = copier_for(&re.place.of_a_goal(&re.names))
                                .with_level_names(re.level_names.clone())
                                .with_output_cap(most)
                                .asking(in_hand.get().filter(|_| asks));
                            let (depth, by_level) = (names.len(), re.names.by_level());
                            let copy = copier.term_of_an_earlier_line(&names, depth, by_level, t);
                            crate::message::antt_syntax::term(&copy)
                        };
                        let again = || {
                            let text = Some(print(true)).filter(|it| *it != stands.glued);
                            text.filter(|_| print(false) == stands.glued)
                        };
                        let again = antt_terms::store::catch_resource_limit(again);
                        if let Ok(Some(text)) = again.inspect_err(no_room) {
                            stands.set_glued(text);
                        }
                    }
                    let anew = lines.iter().filter_map(|line| Some((line.at, line.ty?)));
                    for (at, t) in anew.chain(re.wide.iter().copied()) {
                        let Some(e) = now_at(at).and_then(|k| g.context.get_mut(k)) else {
                            continue;
                        };
                        if e.ty_lines.is_some() || !crate::report::hypothesis_is_wide(e) {
                            continue;
                        }
                        let Some(stands) = e.ty.as_ref().map(|ty| &ty.glued) else {
                            continue;
                        };
                        let around = crate::report::around_a_hypothesis(e);
                        e.ty_lines = filled((t, names.len() as u32), None, stands, around);
                    }
                    let anew = (lines.iter())
                        .filter_map(|line| Some((line.at, line.value?, line.against)));
                    let as_recorded = re.wide_values.iter().filter_map(|wide| match wide.of {
                        ValueOf::Line(at) => Some((at, wide.value, wide.against)),
                        ValueOf::Face(_) => None,
                    });
                    for (at, value, against) in anew.chain(as_recorded) {
                        if let Some(e) = now_at(at).and_then(|k| g.context.get_mut(k))
                            && e.value_lines.is_none()
                            && crate::report::value_is_wide(e)
                            && let Some(stands) = &e.value
                        {
                            let around = crate::report::around_a_value(e);
                            e.value_lines = filled(value, against, &stands.glued, around);
                        }
                    }
                }
            }
            if job.paths {
                let Ok(spec) = &job.spec else { continue };
                if let Err(what) = self.paths_of_records(spec, limits, &mut g.records) {
                    self.caught(during, &what);
                    broke.get_or_insert((what, g.span));
                }
                continue;
            }
            if !job.fields.is_empty() || !job.lines.is_empty() {
                let Ok(spec) = &job.spec else { continue };
                // (The length of a type is taken as with its `let`s written out.)
                let spared_in = bytes_spared(self.globals.terms(), spec, &g.context);
                let known = PassedComputed::default();
                let print = |place: &crate::elab::Place, names: &[antt_terms::syntax::Name], t| {
                    let copier = (copier_for(place).with_level_names(spec.level_names.clone()))
                        .with_output_cap(most);
                    let copier = self.for_a_computed_form(copier, (spec, during), &known);
                    let by_level = spec.names.by_level();
                    let term = copier.term_of_a_context_leaving_out(names, by_level, t);
                    let text = crate::message::antt_syntax::term(&term);
                    let private = copier.wrote_a_private_field();
                    // (and as the rule prints it, as `spared_in` measures)
                    let by_the_rule = in_hand.get().map_or(text.clone(), |_| {
                        let copier = copier.asking(None);
                        let term = copier.term_of_a_context_leaving_out(names, by_level, t);
                        crate::message::antt_syntax::term(&term)
                    });
                    let more = spared_in(t) + by_the_rule.len().saturating_sub(text.len());
                    // (a form with another module's private field does not paste back, so the type stands as stated)
                    let term = (!private).then_some((term, more, by_the_rule));
                    (crate::report::cap_of_a_goal(text), term)
                };
                // (A line that fits keeps its stated type, so a definition in it is opened only if something fires or a long call shrinks.)
                let ts = self.globals.terms();
                let spared: Vec<usize> = match ts.get(spec.goal) {
                    Tm::Rec(all) => (0..all.len())
                        .map(|k| spared_in(ts.field(all, k).1))
                        .collect(),
                    _ => Vec::new(),
                };
                let fits = Vec::from_iter(job.lines.iter().zip(&spared).map(|(name, more)| {
                    (g.context.iter())
                        .any(|e| e.name == *name && !crate::report::would_be_wide(e, *more))
                }));
                let stands = |k| match fits.get(k) {
                    Some(true) => antt_text::readback::Stands::Inside,
                    _ => antt_text::readback::Stands::AsAHypothesis,
                };
                let steps = crate::elab::COMPUTED_GOAL_STEPS;
                let limits = match job.lines.is_empty() || lines_ran_out {
                    true => limits,
                    false => session.with_max_steps(session.max_steps.min(steps)),
                };
                match self.types_of_fields(spec, limits, &stands, &print) {
                    Ok(texts) => {
                        lines_ran_out |= texts.len() < job.lines.len();
                        let mut texts = texts.into_iter();
                        use antt_text::show::{Node, Syntax, Term, variables_shown};
                        // (the variables whose lines have a remark: most of them cannot be written at the hole)
                        let remarked = Vec::from_iter(
                            (g.context.iter().filter(|e| !e.in_scope || e.note.is_some()))
                                .map(|e| e.name.clone()),
                        );
                        let pastes = |text: &str, term: &Term, stated: &str| {
                            let there = |x: &str| crate::report::a_print_names(stated, x);
                            (variables_shown(Syntax::Surface, term).iter())
                                .all(|x| !remarked.contains(x) || there(&crate::names::written(x)))
                                && bound_text_is_no_worse(text, stated, limits.stack)
                        };
                        // (A record type with labels says more than a call that is too wide for a line, also if it is longer: a callee's clauses.)
                        let opens = |k: usize, text: &str, term: &Term, stated: &str| {
                            matches!(term.node(term.root()), Node::RecTy(_))
                                && matches!(ts.get(spec.goal), Tm::Rec(types) if !matches!(ts.get(ts.field(types, k).1), Tm::RecTy(_)))
                                && stated.len() + spared[k] > crate::report::BY_SHAPE.width
                                && pastes(text, term, stated)
                        };
                        // (The line's own text may have been filled in since, so the form is held against the term that it was computed from.)
                        let names = Vec::from_iter(spec.names.names.iter().map(|s| ts.name(s)));
                        let place = spec.place.of_a_goal(&spec.names);
                        let has_computed = |k: usize, text: &str, by_the_rule: &str| {
                            let Tm::Rec(types) = ts.get(spec.goal) else {
                                return false;
                            };
                            let from = || print(&place, &names, ts.field(types, k).1);
                            (antt_terms::store::catch_resource_limit(from).inspect_err(no_room))
                                .is_ok_and(|from| {
                                    from.0 != text && from.1.is_none_or(|it| it.2 != by_the_rule)
                                })
                        };
                        // (The most bytes of such a form: of each field, and of all such lines of the goal together. Half of what the text shows whole, so that such a line can be filled.)
                        let mut bytes = crate::report::WHOLE_IN_TEXT / 2;
                        let lines = job.lines.iter().zip(texts.by_ref());
                        for (k, (name, (text, term))) in lines.enumerate() {
                            // (a line that the second printing dropped or left unnamed stands as stated)
                            let Some(e) = g.context.iter_mut().find(|e| e.name == *name) else {
                                continue;
                            };
                            let listed = g.records.iter().any(|it| it.variable == *name);
                            let (Some(ty), Some((term, more, by_the_rule))) = (e.ty.as_mut(), term)
                            else {
                                continue;
                            };
                            // (a hole counts as one byte)
                            let long =
                                |t: &str| t.len() - 2 * t.matches(antt_text::atoms::HOLE).count();
                            if text == ty.glued {
                                continue;
                            }
                            // (a line that fits has both forms, so the computed one need only fit a line of its own)
                            let beside = || {
                                fits[k]
                                    && !listed
                                    && !crate::report::stated_is_wide(text.len() + more)
                                    && has_computed(k, &text, &by_the_rule)
                            };
                            let stated = || match ts.get(spec.goal) {
                                Tm::Rec(types) if in_hand.get().is_some() => {
                                    let (text, it) = print(&place, &names, ts.field(types, k).1);
                                    it.filter(|_| text == ty.glued).map(|it| it.1)
                                }
                                _ => None,
                            };
                            let stated = antt_terms::store::catch_resource_limit(stated);
                            let stated = stated.inspect_err(no_room).ok().flatten();
                            let its_more = stated.unwrap_or(spared[k]);
                            if long(&text) + more > (long(&ty.glued) + its_more) / 4 * 3
                                && !beside()
                            {
                                if listed
                                    || text.len() > bytes
                                    || !opens(k, &text, &term, &ty.glued)
                                {
                                    continue;
                                }
                                bytes -= text.len();
                            } else if fits[k] && !pastes(&text, &term, &ty.glued) {
                                continue;
                            }
                            ty.stated = Some(std::mem::take(&mut ty.glued));
                            ty.set_glued(text);
                            let (room, around) = crate::report::around_a_hypothesis(e);
                            let fill =
                                || crate::message::antt_syntax::lines_filled(&term, room, around);
                            e.ty_lines = match crate::report::hypothesis_is_wide(e) {
                                true => antt_terms::store::catch_resource_limit(fill)
                                    .inspect_err(no_room)
                                    .unwrap_or(None),
                                false => None,
                            };
                        }
                        let fields = job.fields.iter().zip(texts);
                        for (k, (&(record, field), (text, term))) in fields.enumerate() {
                            let Some((term, ..)) = term else { continue };
                            // (a form that the line would cut says less than a stated type that fits, or that is shorter; but see `opens`)
                            let ty = &mut g.records[record].fields[field].ty;
                            if text.len()
                                <= ty.glued.len().max(crate::report::BY_SHAPE.width / 4 * 3)
                                || text.len() <= bytes && opens(k, &text, &term, &ty.glued)
                            {
                                ty.stated = Some(std::mem::take(&mut ty.glued));
                                ty.set_glued(text);
                            }
                        }
                    }
                    Err(what) => {
                        self.caught(during, &what);
                        broke.get_or_insert((what, g.span));
                    }
                }
                continue;
            }
            let spec = match job.spec {
                Ok(s) => s,
                // (an empty reason: the type is its own normal form, nothing to say; it holds no projection)
                Err(why) if why.is_empty() => {
                    g.projections = Some(Vec::new());
                    continue;
                }
                Err(why) => {
                    g.normal_note = Some(why);
                    continue;
                }
            };
            let ts = self.globals.terms();
            let bind_names: Vec<antt_terms::syntax::Name> =
                spec.names.names.iter().map(|s| ts.name(s)).collect();
            let projections = |copy: &antt_text::show::Term| {
                let shown = antt_text::show::projections_shown(copy).into_iter();
                (shown.filter(|(l, _)| spec.names.unwritable.get(*l as usize) != Some(&true)))
                    .map(|(l, labels)| crate::report::Projection {
                        variable: spec.names.names[l as usize].to_string(),
                        labels,
                    })
                    .collect::<Vec<_>>()
            };
            let its_own = PassedComputed::default();
            let passed = if alone { &its_own } else { &for_both_sides };
            let of_a_form = |place: &crate::elab::Place, by_place| {
                self.for_a_computed_form(copier_with(place, by_place), (&spec, during), passed)
            };
            /// What a goal says in place of a form that antt broke over.
            const BROKE: &str = "antt met an internal error of its own computing it: see this declaration's error or note";
            // A goal's computed form, in a small task of its own: the normal form's may run out, and a task that has
            // met a limit evaluates nothing more. The read-back stops when three quarters of the steps that are left to it are spent, and leaves
            // the rest out, so that the limit itself is met only by one computation that takes the last quarter alone.
            if alone && !beside.normal_alone {
                // (A hole's goal is what its author works on, so it has more steps than a term that a refusal quotes.)
                let budget = match beside.computed_alone {
                    true => crate::elab::NF_GOAL_STEPS,
                    false => crate::elab::COMPUTED_GOAL_STEPS,
                };
                let limits = session.with_max_steps(session.max_steps.min(budget));
                // (far more values than a text can show)
                const MOST_VALUES: u32 = 1 << 19;
                let room = std::cell::Cell::new(MOST_VALUES);
                let told = (job.side.as_ref()).and_then(|side| side.part_of_the_goal.as_deref());
                let unfolds_its_head =
                    matches!(told, Some(crate::elab::error::Related::PartOfTheGoal(_)));
                let small = |looks| {
                    let seen =
                        crate::elab::seen::Seen::new(self.table, self.globals, self.recorder);
                    let values = room.get();
                    let (done, steps) = self.in_its_context(&spec, limits, |r, cx| {
                        self.fault_here(FaultAt::ComputedForm, declaration);
                        room.set(values);
                        let mut v = r.eval(cx.env, spec.goal);
                        if unfolds_its_head {
                            v = r.m.force(v);
                        }
                        let left = limits.max_steps.saturating_sub(r.steps());
                        let until = r.steps().saturating_add(left / 4 * 3);
                        let v = (v, antt_text::readback::Stands::AsAGoal);
                        let (t, written) =
                            r.computed((cx, seen, &spec), v, (until, looks), Some(&room));
                        let stopped = r.steps() > until || room.get() == 0;
                        // (a form that is cut before anything has computed says less than the type as stated)
                        let a_let = matches!(r.ts.get(spec.goal), antt_terms::syntax::Tm::Var(_));
                        let t = if stopped && !r.moved && !a_let {
                            spec.goal
                        } else {
                            t
                        };
                        (t, stopped, spec.place.read.and(&r.reads()), written)
                    });
                    spent.set(spent.get() + steps);
                    #[cfg(test)]
                    COMPUTED_FORMS_TOOK.set(COMPUTED_FORMS_TOOK.get() + steps);
                    if let Ok(Ok((t, false, read, written))) = &done {
                        let over = (&spec, read, &written[..]);
                        self.audit_the_calls_shown(declaration, over, &[*t]);
                    }
                    done
                };
                let copy = |t, place: &crate::elab::Place| {
                    let copier = (of_a_form(place, alone))
                        .with_level_names(spec.level_names.clone())
                        .with_output_cap(most);
                    let by_level = spec.names.by_level();
                    let term = copier.term_of_a_context_leaving_out(&bind_names, by_level, t);
                    (term, copier.wrote_a_private_field())
                };
                let text = |t, read: &crate::elab::BodiesRead, written: &[_]| {
                    let place = crate::elab::Place {
                        read: read.clone(),
                        written: written.into(),
                        calls_stay: true,
                        ..spec.place.of_a_goal(&spec.names)
                    };
                    let hashes = self.table.hashes(self.globals);
                    (self.recorder).printed(hashes, self.globals, &self.table.home, t);
                    antt_terms::store::catch_resource_limit(|| {
                        crate::message::antt_syntax::term(&copy(t, &place).0)
                    })
                    .inspect_err(|met| self.recorder.limit_felt(Limit::of(met.resource)))
                };
                // (the display's own step budget is the same in every run; any other limit is this run's, and what the goal then shows
                // holds for these limits only)
                let own_budget = limits.max_steps == budget;
                let small = |looks| {
                    let done = small(looks);
                    let met = match &done {
                        Ok(Ok((_, true, ..))) if room.get() != 0 => Some(Limit::Steps),
                        Ok(_) => None,
                        Err(e) => Some(e.limit.map_or(Limit::Steps, Limit::of)),
                    };
                    if let Some(limit) = met.filter(|met| !(own_budget && *met == Limit::Steps)) {
                        self.recorder.limit_felt(limit);
                    }
                    done
                };
                let [tried, shortened] = [false, false].map(std::cell::Cell::new);
                let small = std::panic::AssertUnwindSafe(|| {
                    let short = small([Some(&tried), Some(&shortened)]);
                    // (if a long call gave way, or the reading was cut short, the goal is read again with long calls left alone, and the two are held against each other)
                    let idle = matches!(short, Ok(Ok((t, ..))) if t == spec.goal);
                    if idle
                        || matches!(short, Ok(Ok((_, false, ..))) | Ok(Err(_))) && !shortened.get()
                    {
                        return short;
                    }
                    // (Beside a whole form that can be pasted the other is shown only if its print is no longer. With many more values than that form has bytes it is taken to be
                    // longer, and is not read to its end. That is a guess: an argument that the print leaves out takes no bytes.)
                    let values = match &short {
                        Ok(Ok((a, false, its, calls))) => (text(*a, its, calls).ok())
                            .filter(|short| bound_text_is_no_worse(short, "x", limits.stack))
                            .map_or(MOST_VALUES, |short| short.len() as u32 + 64),
                        _ => MOST_VALUES,
                    };
                    let small = |looks| {
                        room.set(values);
                        small(looks)
                    };
                    // (where the steps ran out after a look under a λ, the goal shows what it would without)
                    tried.set(false);
                    let plain = match small([Some(&tried), None]) {
                        Ok(Ok((_, true, ..))) | Err(_) if tried.get() => small([None, None]),
                        done => done,
                    };
                    let taken = match (&short, &plain) {
                        (Ok(Ok((a, false, its, calls))), Ok(Ok((b, false, read, written)))) => {
                            matches!((text(*a, its, calls), text(*b, read, written)),
                                (Ok(short), Ok(plain)) if reads_better(&short, &plain, limits.stack))
                        }
                        (short, _) => matches!(short, Ok(Ok((_, false, ..)))),
                    };
                    if taken { short } else { plain }
                });
                match std::panic::catch_unwind(small) {
                    Ok(Ok(Ok((t, stopped, read, written)))) => {
                        let place = crate::elab::Place {
                            read,
                            written: written.into(),
                            ..spec.place.of_a_goal(&spec.names)
                        };
                        let printed = antt_terms::store::catch_resource_limit(|| {
                            let (term, private) = copy(t, &place);
                            let shape = crate::message::antt_syntax::has_a_shape(&term);
                            (
                                crate::message::antt_syntax::term(&term),
                                shape,
                                term,
                                private,
                            )
                        });
                        match printed {
                            // (a form with another module's private field does not paste back, so it is not shown)
                            Ok((.., true)) => {
                                let hashes = self.table.hashes(self.globals);
                                (self.recorder).printed(hashes, self.globals, &self.table.home, t);
                            }
                            Ok((text, has_a_shape, term, false)) => {
                                (self.recorder).printed(
                                    self.table.hashes(self.globals),
                                    self.globals,
                                    &self.table.home,
                                    t,
                                );
                                let text = crate::report::cap_of_a_goal(text);
                                // (what fits on one line is left on one line)
                                let long = shown.glued.len() + text.len() > crate::report::ONE_LINE;
                                // (a type that is no function type and no product is laid out too, if it is too wide for a line)
                                let wide = text.len() > crate::report::BY_SHAPE.width;
                                let stated = |at| {
                                    copier_for(at)
                                        .with_level_names(spec.level_names.clone())
                                        .with_output_cap(most)
                                        .term_of_a_context_leaving_out(
                                            &bind_names,
                                            spec.names.by_level(),
                                            spec.goal,
                                        )
                                };
                                let as_stated = spec.place.of_a_goal(&spec.names);
                                let both = || {
                                    [copy(t, &place).0, stated(&as_stated)]
                                        .map(|it| crate::message::antt_syntax::term(&it))
                                };
                                let stands = || {
                                    let it =
                                        || crate::message::antt_syntax::term(&stated(&as_stated));
                                    antt_terms::store::catch_resource_limit(it)
                                        .inspect_err(no_room)
                                        .is_ok_and(|it| it == shown.glued)
                                };
                                // (a form that was stopped and has no shape to show says less than the type as stated)
                                let whole = |it| crate::report::is_whole_within(it, usize::MAX);
                                let less =
                                    stopped && !whole(&text) && !has_a_shape && whole(&shown.glued);
                                let differs = text != shown.glued
                                    && (beside.computed_alone || !less)
                                    && !(alike_by_the_rule(&both) && stands());
                                let wide = wide
                                    && (differs
                                        || shown.glued.len() > crate::report::BY_SHAPE.width);
                                let term = match differs || text == shown.glued {
                                    true => term,
                                    false => stated(&as_stated),
                                };
                                g.computed = differs.then_some(text);
                                if beside.computed_alone {
                                    // (held against the stated type as this printer writes it: a message quotes it otherwise, or a part of it)
                                    let stated = || {
                                        antt_terms::store::catch_resource_limit(|| {
                                            crate::message::antt_syntax::term(&stated(&place))
                                        })
                                    };
                                    let much_shorter = |bytes: usize| {
                                        stated().is_ok_and(|it| bytes <= it.len() / 4 * 3)
                                            && bytes <= crate::report::PRINT_CAP / 4 * 3
                                    };
                                    // (the quote has whole paths, so short names alone make another text)
                                    if term.supposes_a_line() && g.computed == stated().ok() {
                                        continue;
                                    }
                                    let bytes = g.computed.as_ref().map(String::len);
                                    let told_beside =
                                        job.side.as_ref().is_some_and(|side| side.told_beside);
                                    if !stopped
                                        && bytes.is_some_and(|bytes| match told_beside {
                                            _ if beside.however_long => true,
                                            true => bytes <= MOST_TOLD_BESIDE,
                                            false => much_shorter(bytes),
                                        })
                                    {
                                        beside.copies.push((job.goal, term));
                                    }
                                    continue;
                                }
                                g.projections = Some(projections(&term));
                                if g.computed.is_some()
                                    && let Ok(stated) =
                                        antt_terms::store::catch_resource_limit(|| {
                                            stated(&as_stated)
                                        })
                                        .inspect_err(no_room)
                                {
                                    let shown = antt_text::show::items_shown(&stated);
                                    let seen = crate::elab::seen::Seen::new(
                                        self.table,
                                        self.globals,
                                        self.recorder,
                                    );
                                    let of = shown.filter_map(|it| seen.module_of(it));
                                    let of: std::collections::BTreeSet<&str> = of.collect();
                                    g.stated_from = of.into_iter().map(Into::into).collect();
                                }
                                // (where nothing computes, the text is the type as it is stated: it is laid out if it is too wide for a line)
                                let laid_out = match g.computed {
                                    Some(_) => long && (has_a_shape || wide),
                                    None => wide,
                                };
                                if laid_out {
                                    // (if that takes more of this run's stack than there is, the goal stays on one line)
                                    let laid = antt_terms::store::catch_resource_limit(|| {
                                        let room = crate::report::BY_SHAPE;
                                        crate::message::antt_syntax::lines_by_shape(&term, room)
                                    });
                                    match laid {
                                        Ok(laid) => {
                                            // Which variables are out of scope at the hole AND occur free in the term. The display then keeps those of them
                                            // that its text shows. It takes both: one that stands only in an implicit argument that is left out is not shown, and a
                                            // binder of the type's own may be shown by the name of a variable of the context that the type does not mention.
                                            let free =
                                                out_of_scope_in(ts, t, &spec.names, &g.context);
                                            g.by_shape = laid.map(|laid| {
                                                crate::report::ByShape::of(laid, &|name| {
                                                    free.contains(name)
                                                })
                                            });
                                        }
                                        Err(met) => {
                                            self.recorder.limit_felt(Limit::of(met.resource))
                                        }
                                    }
                                }
                                // The stated type stands under a computed form that has a line of its own. Where it is too wide for a line, it is filled over
                                // lines: from a copy of the term, as every display is, made as the record's texts are printed
                                // again above. The lines are kept only if that copy reads as the text that stands.
                                // A display of a form that has no shape is that form's one line, broken. So the stated type stands whole under it too, and is not cut short
                                // as under a display by shape: then the lines are kept though there be only one.
                                // It also stands whole under a computed form that `antt check` does not show whole.
                                let broken_line = g.by_shape.is_some() && !has_a_shape;
                                let stands_whole = g.by_shape.is_none()
                                    || !computed_is_shown_whole(g.computed.as_deref());
                                let too_wide = stands_whole
                                    && crate::report::stated_is_wide(shown.glued.len());
                                if g.computed.is_some() && (broken_line || too_wide) {
                                    let filled = antt_terms::store::catch_resource_limit(|| {
                                        let stated = copier_for(&spec.place.of_a_goal(&spec.names))
                                            .with_level_names(spec.level_names.clone())
                                            .with_output_cap(most)
                                            .term_of_an_earlier_line(
                                                &bind_names,
                                                bind_names.len(),
                                                spec.names.by_level(),
                                                spec.goal,
                                            );
                                        let room = crate::report::UNDER_A_COMPUTED_FORM;
                                        (crate::message::antt_syntax::term(&stated) == shown.glued)
                                            .then(|| {
                                                // (the caller closes the bracket behind the last line)
                                                crate::message::antt_syntax::lines_filled(
                                                    &stated,
                                                    room,
                                                    (0, 1),
                                                )
                                            })
                                            .flatten()
                                    });
                                    match filled {
                                        Ok(lines) => g.stated_lines = lines,
                                        Err(met) => {
                                            self.recorder.limit_felt(Limit::of(met.resource))
                                        }
                                    }
                                }
                            }
                            // (too deep to print on this run's stack)
                            Err(met) => self.recorder.limit_felt(Limit::of(met.resource)),
                        }
                    }
                    // (the context cannot be rebuilt: the normal form's task below says why)
                    Ok(Ok(Err(_))) => {}
                    Ok(Err(e)) => {
                        // (only a limit ends a small task early, and its error names it)
                        let which = e.limit.map_or(Limit::Steps, Limit::of);
                        let at_the_steps =
                            (Refusal::of_words(e).message).starts_with("stopped at the step limit");
                        if !(own_budget && at_the_steps) {
                            self.recorder.limit_felt(which);
                        }
                    }
                    Err(payload) => match bug_sentence(payload) {
                        Ok(what) => {
                            g.normal_note = Some(BROKE.into());
                            self.caught(during, &what);
                            broke.get_or_insert((what, g.span));
                            continue;
                        }
                        Err(payload) => std::panic::resume_unwind(payload),
                    },
                }
                if beside.computed_alone {
                    continue;
                }
                // Where there is no computed form and nothing is laid out yet, the type as it is stated is laid out all the same, if it is too wide for a line: from a copy
                // of the term, kept only if the copy reads as the text that stands. That is so where the task ran out of its steps or found no context to rebuild. (It is
                // also so where the form read as the stated type and could not be laid out: then this fails likewise.)
                if g.computed.is_none()
                    && g.by_shape.is_none()
                    && shown.glued.len() > crate::report::BY_SHAPE.width
                {
                    let laid = antt_terms::store::catch_resource_limit(|| {
                        let stated = copier_for(&spec.place.of_a_goal(&spec.names))
                            .with_level_names(spec.level_names.clone())
                            .with_output_cap(most)
                            .term_of_an_earlier_line(
                                &bind_names,
                                bind_names.len(),
                                spec.names.by_level(),
                                spec.goal,
                            );
                        (crate::message::antt_syntax::term(&stated) == shown.glued)
                            .then(|| {
                                let room = crate::report::BY_SHAPE;
                                crate::message::antt_syntax::lines_by_shape(&stated, room)
                            })
                            .flatten()
                    });
                    // (which variables are out of scope at the hole and occur free in the term, as for the display above)
                    let free = out_of_scope_in(ts, spec.goal, &spec.names, &g.context);
                    match laid {
                        Ok(laid) => {
                            g.by_shape = laid.map(|laid| {
                                crate::report::ByShape::of(laid, &|name| free.contains(name))
                            });
                        }
                        Err(met) => self.recorder.limit_felt(Limit::of(met.resource)),
                    }
                }
            }
            // (A closed side of a refusal is most often a test that runs a definition, whose author wants the value. It may take twice the steps that the
            // task had taken at the refusal, if that is more, within the step limit, a trial run's too, and in little memory. What it shows is in no record. Not beside a side that ran out: then neither is shown.)
            let both_may_be_shown = beside.known.iter().all(|it| it.2.is_ok());
            let limits = match &job.side {
                Some(side) if spec.depth == 0 && both_may_be_shown => {
                    let more =
                        (side.spent.saturating_mul(2)).min(self.in_a_trial.unwrap_or(u64::MAX));
                    let more = limits.max_steps.max(more);
                    antt_terms::store::Limits {
                        max_bytes: session.max_bytes.min(CLOSED_SIDE_BYTES),
                        ..session.with_max_steps(session.max_steps.min(more))
                    }
                }
                _ => limits,
            };
            let showing_ran_out = std::cell::Cell::new(false);
            let small = |whole: bool| {
                let read = |r: &mut OfValues<'_, '_>, cx: &Context| {
                    self.fault_here(FaultAt::NormalForm, declaration);
                    #[cfg(test)]
                    NORMAL_FORMS_BEGUN.update(|n| n + 1);
                    let v = r.eval(cx.env, spec.goal);
                    let all = Unfolding::Everything;
                    let normal = whole.then(|| r.quote_in(Q::new(spec.depth), v, all));
                    #[cfg(test)]
                    if let (true, Some(t)) = (self.table.no_call_shown, normal) {
                        return (normal, t, Vec::new(), spec.place.read.and(&r.reads()));
                    }
                    let show = |r: &mut OfValues<'_, '_>| {
                        let (v, until) = ((None, v), limits.max_steps);
                        r.normal_as_shown((cx, seen, &spec), v, until, (None, None))
