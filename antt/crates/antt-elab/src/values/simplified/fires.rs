// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether something fires at the head of a call, and what is shown then. A link is a definition with its arguments, which make the call, and with what waits for
//! the call's value: fields, dimensions and matches. Something fires if a clause is chosen or an elimination goes through; a call that waits for an argument stays.

use super::super::calls::{
    Head, Link, WrittenCalls, arguments, hands_its_eliminator_on, is_app, is_elim,
};
use super::super::read::{Frame, Reader, Whnf};
use super::texts::{
    Heads, field_calls_a_definition, head, headed_by_an_elimination, is_written_as_a_record,
};
use antt_terms::syntax::{Tm, TmId};
use antt_text::readback::ByCases;
use antt_values::{Val, View};

/// How many records deep a call's arguments are searched for what the call is stuck on.
const TUPLES_DEEP: u32 = 2;

/// What a definition does with its arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sort {
    /// an operation that the machine computes
    Native,
    ByCases,
    /// its body begins with an elimination that chooses no clause
    Eliminates,
    /// none of these, or it does not unfold here
    StandsFor,
}

/// Why a call gives way.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fired {
    /// a function by cases has chosen one, or a native operation has computed
    AClause,
    /// an elimination that chooses no clause has gone through
    Another,
    /// the call still waits, and is only shown in another form
    Nothing,
}

/// How the next form came of a call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum By {
    Unfolding,
    /// what waited for the call has taken its value apart
    Taking,
    /// the same, and the call came to its value through other calls
    TakingLater,
}

/// How many eliminations wait for the call.
pub(super) fn waiting(link: &Link) -> usize {
    link.rest().iter().filter(|it| !is_app(it)).count()
}

impl Reader<'_, '_> {
    pub(super) fn sort_of_call(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Sort {
        if self.m.is_operation(link.spine.head) {
            return Sort::Native;
        }
        // (a definition that does not unfold here is not judged by its body)
        let body = (link.spine.head.waits()).then(|| self.body_through_a_seal(link.def));
        let Some(body) = body.flatten() else {
            return Sort::StandsFor;
        };
        match headed_by_an_elimination(self.ts, body) {
            Some(Heads::AnEliminator) => Sort::ByCases,
            _ if calls.by_cases(link.def).is_some() => Sort::ByCases,
            Some(Heads::Another) => Sort::Eliminates,
            None if self.goes_through_a_memo(link, calls) => Sort::ByCases,
            None => Sort::StandsFor,
        }
    }

    /// Recursion on deeper parts than the next is compiled through `rec_below`; true of a call of such a function.
    fn goes_through_a_memo(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        let hands_on = |body| {
            hands_its_eliminator_on(self.ts, body)
                && matches!(head(self.ts, body), Tm::Def(d, _) if calls.seen.is_a_memo(d))
        };
        calls.by_cases(link.def) == Some(ByCases::ThroughAMemo)
            || self.body_through_a_seal(link.def).is_some_and(hands_on)
            || self.runs_a_functions_step(link, calls)
    }

    /// Whether it is a data type's `rec_below` or `below` applied to the step of a function by cases: the form in which such a call of a `where` function is met.
    fn runs_a_functions_step(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        calls.seen.is_a_memo(link.def)
            && arguments(link.frames()).any(|x| {
                let w = self.force(x);
                match (self.link(w), self.marked(w.v)) {
                    (Some(step), _) => calls.seen.is_a_step(step.def),
                    (_, Some(((under, _), _))) => calls.seen.is_a_memo_of(link.def, under),
                    _ => false,
                }
            })
    }

    /// Whether it is a name that an `open` line brought from a record literal, whose field calls a definition. The name counts as that definition.
    pub(super) fn is_an_opened_function(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
        let Some(&Frame::Proj(label)) = link.rest().first() else {
            return false;
        };
        let label = self.name(label);
        self.is_generated(link.def)
            && (self.maker(link, calls))
                .is_some_and(|body| field_calls_a_definition(self.ts, body, label))
    }

    /// The head form of `v`, reached call by call so that what it holds stays folded. It is kept in `v`'s cell for later readings, unless a blank is solved: then it
    /// may have been read through a solution.
    pub(super) fn end_of(&mut self, v: Val) -> Whnf {
        self.m.meter.probe();
        let first = self.through_solutions(v);
        let mut w = first;
        while w.glued {
            if w.v.waits() && self.m.cell(w.v).some().is_some_and(|it| !it.waits()) {
                return self.force_full(w.v);
            }
            self.step();
            // (a call beneath what waits is taken to its end by itself, so that a nest of calls is gone through once)
            let waited_for = |it: &Link| waiting(it) > 0 && it.spine.head.waits();
            if let Some(link) = self.link(w).filter(waited_for) {
                let call = self.alone(&link);
                let form = self.end_of(call.v);
                w = self.under(form.v, link.rest());
                continue;
            }
            let next = self.unfolding(w);
            w = match next.glued || next.v == w.v {
                true => next,
                false => self.through_solutions(next.v),
            };
        }
        if first.v.waits() && !self.metas.any_is_solved() {
            self.m.set_cell(first.v, w.v);
        }
        w
    }

    /// The call without what stands after its arguments.
    fn alone(&mut self, link: &Link) -> Whnf {
        match link.rest() {
            [] => link.whnf(),
            _ => {
                let call = self.upto(&link.spine, link.spine.arguments());
                self.force(call)
            }
        }
    }

    /// What `on` comes to under the frames.
    fn under(&mut self, on: Val, frames: &[Frame]) -> Whnf {
        let whole = frames.iter().fold(on, |on, frame| match *frame {
            Frame::App(x) => self.m.app(on, x),
            Frame::Proj(label) => self.m.proj(on, label),
            Frame::ExtApp(it) | Frame::Elim(it) => self.m.replay(it, on),
        });
        self.through_solutions(whole)
    }

    /// What the frames after the call's arguments make of the call's value, if that is not stuck.
    pub(super) fn past_the_call(&mut self, link: &Link) -> Option<Whnf> {
        let call = self.alone(link);
        let form = self.end_of(call.v);
        let past = (!form.v.stuck()).then(|| self.under(form.v, link.rest()))?;
        // (a match may give back the very call that it has just taken apart: then that call's value is given)
        let again = self.m.principal_of(past.v);
        if !(past.glued && again.waits() && self.m.was_asked(again)) {
            return Some(past);
        }
        let (mut last, mut next) = (call, self.unfolding(call));
        while self.m.parts(again).len() == 1 && next.glued {
            self.step();
            (last, next) = (next, self.unfolding(next));
        }
        let given = !next.glued && again == last.v;
        Some(if given { self.unfolding(past) } else { past })
    }

    /// `Some` if `past` ends in the fields that were taken of the call, now taken of something else. It tells whether [`Self::maker`] is written as a record.
    pub(super) fn hands_a_field_on(
        &mut self,
        link: &Link,
        past: Whnf,
        calls: &WrittenCalls<'_>,
    ) -> Option<bool> {
        let frames = (past.v.neutral()).then(|| self.spine(past.v).frames)?;
        let mut now = frames.iter().rev().filter(|it| !is_app(it));
        let mut then = link.rest().iter().rev().filter(|it| !is_app(it));
        let alike = then
            .all(|a| matches!((a, now.next()), (Frame::Proj(a), Some(Frame::Proj(b))) if a == b));
        alike.then(|| {
            (self.maker(link, calls)).is_some_and(|it| is_written_as_a_record(self.ts, it))
        })
    }

    /// The body of the last definition among [`Self::names_on_the_way`] that was unfolded.
    fn maker(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Option<TmId> {
        let call = self.alone(link);
        let call = self.link(call)?;
        let way = self.names_on_the_way(&call, calls);
        let last = self.link(*way.iter().rev().nth(1)?)?;
        self.body_through_a_seal(last.def)
    }

    /// The link, then what it unfolds to, one form after the other, as long as each is a bare call that only stands for something.
    pub(super) fn names_on_the_way(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Vec<Whnf> {
        let mut all = vec![link.whnf()];
        while let Some(last) = self.link(all[all.len() - 1])
            && last.rest().is_empty()
            && self.sort_of_call(&last, calls) == Sort::StandsFor
        {
            self.step();
            all.push(self.unfolding(last.whnf()));
        }
        all
    }

    /// What is shown in place of the link, and why: something fires at its head, antt numbered its name, or a match waits for its call, so that no name stands for
    /// the whole. `None`: it stays. `taken`: how many eliminations waited for the call at which the reading began.
    pub(super) fn gives_way(
        &mut self,
        (link, taken): (&Link, usize),
        calls: &WrittenCalls<'_>,
    ) -> Option<(Whnf, Fired)> {
        self.step();
        // (a memo at a function's step is unfolded to the function's eliminator, from which the call is recognized)
        let a_memo = self.runs_a_functions_step(link, calls)
            && (self.body_through_a_seal(link.def))
                .is_some_and(|it| headed_by_an_elimination(self.ts, it).is_some());
        let (a_match, taken) = (link.rest().iter().any(is_elim), taken.max(waiting(link)));
        if a_memo || self.is_numbered(link.def) {
            let next = Some(self.unfolding(link.whnf())).filter(|it| it.v != link.v)?;
            let fired = match self.sort_of_call(link, calls) {
                Sort::ByCases => Fired::AClause,
                _ => Fired::Nothing,
            };
            let found = match a_memo || a_match {
                true => Err(next),
                false => self.comes_to((link, taken), (next, By::Unfolding), fired, calls),
            };
            return Some(found.unwrap_or_else(|it| (it, Fired::Nothing)));
