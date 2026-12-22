






















                        .ok_or(past);
                    && (at_once || for_an_argument(self))
                    && (its.frames.iter().zip(end)).all(|(a, b)| self.same_frame(a, b))
                    && arguments(call.frames()).all(|x| self.force(x).v != link.v)
                    && self.sort_of_call(&link, calls) == Sort::ByCases
                    (_, Some(((under, _), _))) => calls.seen.is_a_memo_of(link.def, under),
                    (self.comes_to((&before, taken), next, Fired::Another, calls)).ok()
                    (Some(step), _) => calls.seen.is_a_step(step.def),
                    .ok()
                    _ => false,
                    case = Some(link);
                    continue;
                    Fired::AClause
                    Fired::Another
                    let before = self.link(way[way.len() - 2])?;
                    let function = self.link(past).filter(|it| it.rest().is_empty());
                    let next = (last.whnf(), By::Unfolding);
                    let x = self.end_of(x).v;
                    return (function.and_then(|it| self.call_gives_way((&it, taken), calls)))
                    self.datum(x).is_some_and(|it| self.m.is_native(it))
                !self.another_call_is_stuck((&stuck, all), itself, calls)
                && !asked
                && !calls.seen.is_a_memo(link.def)
                && !self.m.was_asked(link.spine.head)
                && (through_a_memo || self.runs_a_functions_step(&link, calls));
                && calls.seen.can_be_written_here(link.def)
                && calls.seen.is_a_memo(link.def)
                && deep < TUPLES_DEEP
                && let Some(link) = self.link(w)
                && link.spine.head.waits()
                && matches!(head(self.ts, body), Tm::Def(d, _) if calls.seen.is_a_memo(d))
                && self.the_call_alone_waits(&link, frames)
                (!end.v.stuck() && !self.is_a_function(end.v)).then_some((end, Fired::AClause))
                (next, at_once) = (past, false);
                (next, at_once) = (self.end_of(next.v), false);
                .is_some_and(|body| field_calls_a_definition(self.ts, body, label))
                .is_some_and(|it| headed_by_an_elimination(self.ts, it).is_some());
                .ok_or(next);
                .then_some((next, fired))
                [] => self.call_gives_way((&last, taken), calls),
                _ => Fired::Nothing,
                _ => {
                beneath = Some(link);
                continue;
                continue;
                false
                false => self.comes_to((link, taken), (next, By::Unfolding), fired, calls),
                false => self.through_solutions(next.v),
                found = Some(link.whnf());
                if !(through_a_memo || calls.seen.is_a_step(link.def))
                if at_once && self.is_an_opened_function(&link, calls) {
                if at_once { By::Taking } else { By::TakingLater }
                if its.is_none() && self.hands_a_field_on(link, past, calls) == Some(false) =>
                if w.v.waits() {
                let (first, by_cases) = (self.unfolding(call.whnf()), sort == Sort::ByCases);
                let a_literal = |x| {
                let at_once = self.unfolding(way[way.len() - 1]) == value;
                let call = self.alone(&link);
                let call = self.upto(&link.spine, link.spine.arguments());
                let end = (arguments(call.frames()).all(a_literal)).then(|| self.end_of(call.v))?;
                let fired = if by_cases {
                let form = self.end_of(call.v);
                let found = self.comes_to((link, taken), (past, by), fired, calls);
                let w = self.force(x);
                let way = self.names_on_the_way(&call, calls);
                let way = self.names_on_the_way(&link, calls);
                match (self.link(w), self.marked(w.v)) {
                next = self.unfolding(next);
                None
                own = &own[..own.iter().rposition(|it| !is_app(it)).unwrap_or(0)];
                return Ok((next, fired));
                return self.force_full(w.v);
                return true;
                self.comes_to((call, taken), (first, By::Unfolding), fired, calls)
                self.force(call)
                Some(found.unwrap_or_else(|it| (it, fired)))
                Sort::ByCases => Fired::AClause,
                todo.extend(fields.iter().map(|it| (it, deep + 1)));
                true => Err(next),
                true => next,
                w = self.under(form.v, link.rest());
                w = way[way.len() - 1];
                {
                || !beyond.iter().all(is_app)
                }
                }
                }
                }
                }
                } else {
                };
                };
            && (self.body_through_a_seal(link.def))
            && (self.maker(link, calls))
            && arguments(link.frames()).any(|x| {
            && last.rest().is_empty()
            && self.sort_of_call(&last, calls) == Sort::StandsFor
            (last, next) = (next, self.unfolding(next));
            (self.maker(link, calls)).is_some_and(|it| is_written_as_a_record(self.ts, it))
            (Some((value, _)), Some(call)) => {
            .all(|a| matches!((a, now.next()), (Frame::Proj(a), Some(Frame::Proj(b))) if a == b));
            .and_then(|it| self.stuck_call_beneath(it, all, calls));
            .flatten();
            .then(|| self.past_the_call(link))
            // (a call beneath what waits is taken to its end by itself, so that a nest of calls is gone through once)
            // (its patterns are nested, so it may wait for a part of an argument; the memo tells which call is stuck)
            // (no more waits for the stuck call than was taken of the first)
            // (where no match waits, what is taken apart was computed already or needs no computing: an argument that does is left alone)
            [] => link.whnf(),
            _ => By::Taking,
            _ => for_an_argument(self),
            _ => {
            _ if beneath.as_ref().is_some_and(|it| waiting(it) <= taken) => true,
            _ if by == By::Taking && direct => false,
            _ if by == By::Taking && self.hands_a_field_on(call, first, calls) == Some(true) => {
            _ if calls.by_cases(link.def).is_some() => Sort::ByCases,
            _ if chosen && fired == Fired::AClause && !a_match_waits => false,
            _ if through_a_memo && a_match_waits => {
            all.push(self.unfolding(last.whnf()));
            both.any(|it| r.waits_for_an_argument(it, (stuck.0, own), calls))
            false => Ok((named.unwrap_or(next), fired)),
            for _ in 0..waiting(call) {
            Frame::App(x) => self.m.app(on, x),
            Frame::ExtApp(it) | Frame::Elim(it) => self.m.replay(it, on),
            Frame::Proj(label) => self.m.proj(on, label),
            hands_its_eliminator_on(self.ts, body)
            Head::Unstable(_) if all == 0 => direct,
            Head::Var(_) if by == By::Taking && !a_match_waits => false,
            if (hands_on || self.is_numbered(link.def)) && link.spine.head.waits() {
            if let Some(link) = self.link(w).filter(waited_for) {
            if let View::Rec(_, fields) = self.m.view(w.v)
            if matches(&its.frames) < waiting
            if self.sort_of_call(&link, calls) == Sort::ByCases
            if w.v.waits() && self.m.cell(w.v).some().is_some_and(|it| !it.waits()) {
            if waiting == 0
            let after = self.unfolding(link.whnf());
            let asked = x.waits() && self.m.was_asked(x);
            let beyond = end.get(its.frames.len()..).unwrap_or_default();
            let fired = match self.sort_of_call(link, calls) {
            let found = match a_memo || a_match {
            let found = match last.rest() {
            let hands_on = link.rest().is_empty()
            let mut both = [Some(call), case.as_ref()].into_iter().flatten();
            let mut w = self.force(x);
            let next = self.unfolding(w);
            let next = Some(self.unfolding(link.whnf())).filter(|it| it.v != link.v)?;
            let Some((_, its)) = self.stuck(w).filter(|it| it.0 == head) else {
            let w = self.end_of(w.v);
            let waited_for = |it: &Link| waiting(it) > 0 && it.spine.head.waits();
            next = self.link(after);
            None => its.map(|it| (self.under(it.0.v, link.rest()), fired)),
            None => Sort::StandsFor,
            None if a_match => Some((self.end_of(link.v), Fired::Nothing)),
            None if self.goes_through_a_memo(link, calls) => Sort::ByCases,
            return (!self.is_a_function(next.v))
            return false;
            return found.filter(|it| it.1 != Fired::Nothing);
            return self.call_gives_way((link, taken), calls);
            return Some(found.unwrap_or_else(|it| (it, Fired::Nothing)));
            return Some(past);
            return Sort::Native;
            return Sort::StandsFor;
            self.m.set_cell(first.v, w.v);
            self.step();
            self.step();
            self.step();
            self.step();
            self.step();
            Some(Heads::AnEliminator) => Sort::ByCases,
            Some(Heads::Another) => Sort::Eliminates,
            Some(past)
            Some(past) => self.comes_to((link, taken), (past, by), fired, calls).ok(),
            Some(past) if a_match => {
            sort => {
            Sort::Native => {
            Sort::StandsFor => None,
            through_a_memo |= hands_on;
            todo = todo.into_iter().skip(5).take(1).collect();
            true => Err(named.unwrap_or(next)),
            w = match next.glued || next.v == w.v {
            {
            {
            {
            {
            {
            || self.body_through_a_seal(link.def).is_some_and(hands_on)
            || self.runs_a_functions_step(link, calls)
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
            }
            }
            }
            }
            } else if let Some(past) = self.past_the_call(&link) {
            } else if waiting(&link) <= taken && !link.rest().iter().any(is_elim) {
            } else {
            })
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (call, taken): (&Link, usize),
        (call, taken): (&Link, usize),
        (first, by): (Whnf, By),
        (head, end): (Head, &[Frame]),
        (link, taken): (&Link, usize),
        // (`J` and `J'` wait for their sixth argument alone, the proof of the equation)
        // (a definition that does not unfold here is not judged by its body)
        // (a form with a private field does not paste back)
        // (a match may give back the very call that it has just taken apart: then that call's value is given)
        // (a memo at a function's step is unfolded to the function's eliminator, from which the call is recognized)
        // (fields that were taken of the call, and are taken again, wait for nothing new)
        // (what needs no computing comes first)
        // `at_once`: no call has come between but those that antt made to carry the match
        // `case`: the last match on the way that antt made a definition of; `beneath`: a stuck call for which more waits
        // Something waits for the call: `its` is what the call gives way to by itself, `past` what the waiting frames make of its value.
        alike.then(|| {
        all
        call: &Link,
        calls.by_cases(link.def) == Some(ByCases::ThroughAMemo)
        calls.seen.is_a_memo(link.def)
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        false
        fired: Fired,
        first: Link,
        found
        frames: usize,
        if !(past.glued && again.waits() && self.m.was_asked(again)) {
        if (calls.seen.prim()).is_some_and(|it| [it.j, it.j_sym].contains(&call.def)) {
        if a_memo || self.is_numbered(link.def) {
        if by == By::TakingLater && self.hands_a_field_on(call, next, calls).is_some() {
        if first.v.waits() && !self.metas.any_is_solved() {
        if link.rest().is_empty() {
        if self.m.is_operation(link.spine.head) {
        if way.len() > 1 {
        let (a_match, taken) = (link.rest().iter().any(is_elim), taken.max(waiting(link)));
        let (all, itself) = (stuck.1.frames.len(), std::slice::from_ref(call));
        let (mut case, mut beneath) = (None, None);
        let (mut last, mut next) = (call, self.unfolding(call));
        let (mut next, mut at_once) = (first, by != By::TakingLater);
        let (mut next, mut found) = (Some(first), None);
        let a_match_waits = stuck.1.frames.iter().any(is_elim);
        let a_memo = self.runs_a_functions_step(link, calls)
        let again = self.m.principal_of(past.v);
        let alike = then
        let body = (link.spine.head.waits()).then(|| self.body_through_a_seal(link.def));
        let by = match (its, self.link(call)) {
        let call = self.alone(link);
        let call = self.alone(link);
        let call = self.alone(link);
        let call = self.link(call)?;
        let chosen = direct || at_once && through_a_memo;
        let direct = at_once && next == first;
        let fired = its.map_or(Fired::Another, |it| it.1);
        let first = self.through_solutions(v);
        let for_an_argument = |r: &mut Self| {
        let form = self.end_of(call.v);
        let frames = (past.v.neutral()).then(|| self.spine(past.v).frames)?;
        let given = !next.glued && again == last.v;
        let hands_on = |body| {
        let its = (self.link(call)).and_then(|call| self.call_gives_way((&call, more), calls));
        let label = self.name(label);
        let last = self.link(*way.iter().rev().nth(1)?)?;
        let last = self.link(way[way.len() - 1])?;
        let matches = |frames: &[Frame]| frames.iter().filter(|it| is_elim(it)).count();
        let more = taken - waiting(link);
        let mut all = vec![link.whnf()];
        let mut now = frames.iter().rev().filter(|it| !is_app(it));
        let mut own = stuck.1.frames.as_slice();
        let mut then = link.rest().iter().rev().filter(|it| !is_app(it));
        let mut through_a_memo = by == By::Unfolding && self.goes_through_a_memo(call, calls);
        let mut todo = Vec::from_iter(arguments(call.frames()).map(|x| (x, 0)));
        let mut w = first;
        let named = (beneath.filter(|_| !waits || nameless))
        let nameless = self.is_numbered(call.def) || call.rest().iter().any(is_elim);
        let past = (!form.v.stuck()).then(|| self.under(form.v, link.rest()))?;
        let past = (its.filter(|it| it.0.glued && !a_match).is_none())
        let Some(&Frame::Proj(label)) = link.rest().first() else {
        let Some(body) = body.flatten() else {
        let Some(stuck) = self.stuck(next) else {
        let waiting = matches(end);
        let waits = match stuck.0 {
        let waits = waits || !a_match_waits && self.takes_a_hidden_field(&stuck.1, calls);
        let way = self.names_on_the_way(&call, calls);
        let way = self.names_on_the_way(call, calls);
        let whole = frames.iter().fold(on, |on, frame| match *frame {
        link: &Link,
        match headed_by_an_elimination(self.ts, body) {
        match link.rest() {
        match past {
        match self.sort_of_call(call, calls) {
        match waits {
        past: Whnf,
        self.body_through_a_seal(last.def)
        self.is_generated(link.def)
        self.m.meter.probe();
        self.m.meter.probe();
        self.step();
        self.through_solutions(whole)
        Some(if given { self.unfolding(past) } else { past })
        todo.sort_by_key(|it| !it.0.waits());
        w
        while let Some((x, deep)) = todo.pop() {
        while let Some(last) = self.link(all[all.len() - 1])
        while let Some(link) = next.filter(|it| !it.rest().iter().any(is_elim)) {
        while let Some(link) = self.link(next) {
        while self.m.parts(again).len() == 1 && next.glued {
        while w.glued {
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
        }
        }
        }
        }
        }
        }
        }
        })
        });
        };
        };
        };
        };
        };
        };
        };
    ) -> bool {
    ) -> Option<(Whnf, Fired)> {
    ) -> Option<(Whnf, Fired)> {
    ) -> Option<bool> {
    ) -> Option<Whnf> {
    ) -> Result<(Whnf, Fired), Whnf> {
    /// [`Self::gives_way`] for a call with nothing after its arguments. One that only stands for another keeps its name unless something fires there.
    /// `Some` if `past` ends in the fields that were taken of the call, now taken of something else. It tells whether [`Self::maker`] is written as a record.
    /// a function by cases has chosen one, or a native operation has computed
    /// Among `first` and its unfoldings, which come to a stuck value of so many `frames`: the last call by cases that is stuck by itself and that the place can write,
    /// an elimination that chooses no clause has gone through
    /// an operation that the machine computes
    /// eliminations wait, to a value that is no function, or to something stuck on none of its arguments. `Ok`: what is shown. `Err`: it has not fired; what is
    /// its body begins with an elimination that chooses no clause
    /// may have been read through a solution.
    /// none of these, or it does not unfold here
    /// Recursion on deeper parts than the next is compiled through `rec_below`; true of a call of such a function.
    /// shown if it has no name to keep.
    /// The body of the last definition among [`Self::names_on_the_way`] that was unfolded.
    /// the call still waits, and is only shown in another form
    /// The call without what stands after its arguments.
    /// The head form of `v`, reached call by call so that what it holds stays folded. It is kept in `v`'s cell for later readings, unless a blank is solved: then it
    /// The link, then what it unfolds to, one form after the other, as long as each is a bare call that only stands for something.
    /// the same, and the call came to its value through other calls
    /// the whole. `None`: it stays. `taken`: how many eliminations waited for the call at which the reading began.
    /// What `on` comes to under the frames.
    /// What is shown in place of the link, and why: something fires at its head, antt numbered its name, or a match waits for its call, so that no name stands for
    /// What the frames after the call's arguments make of the call's value, if that is not stuck.
    /// what waited for the call has taken its value apart
    /// Whether `call` has fired, where `first` is the form that follows it. It has if what follows comes to a call for which no match and no more than `taken`
    /// Whether it is a data type's `rec_below` or `below` applied to the step of a function by cases: the form in which such a call of a `where` function is met.
    /// Whether it is a name that an `open` line brought from a record literal, whose field calls a definition. The name counts as that definition.
    /// Whether the stuck value to which the call has come takes apart one of its arguments, or a component of one that is a tuple.
    /// with what is taken of it.
    AClause,
    Another,
    ByCases,
    Eliminates,
    fn alone(&mut self, link: &Link) -> Whnf {
    fn call_gives_way(
    fn comes_to(
    fn goes_through_a_memo(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
    fn maker(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Option<TmId> {
    fn runs_a_functions_step(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
    fn stuck_call_beneath(
    fn under(&mut self, on: Val, frames: &[Frame]) -> Whnf {
    fn waits_for_an_argument(
    Head, Link, WrittenCalls, arguments, hands_its_eliminator_on, is_app, is_elim,
    Heads, field_calls_a_definition, head, headed_by_an_elimination, is_written_as_a_record,
    link.rest().iter().filter(|it| !is_app(it)).count()
    Native,
    Nothing,
    pub(super) fn end_of(&mut self, v: Val) -> Whnf {
    pub(super) fn gives_way(
    pub(super) fn hands_a_field_on(
    pub(super) fn is_an_opened_function(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> bool {
    pub(super) fn names_on_the_way(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Vec<Whnf> {
    pub(super) fn past_the_call(&mut self, link: &Link) -> Option<Whnf> {
    pub(super) fn sort_of_call(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Sort {
    StandsFor,
    Taking,
    TakingLater,
    Unfolding,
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
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! the call's value: fields, dimensions and matches. Something fires if a clause is chosen or an elimination goes through; a call that waits for an argument stays.
//! Whether something fires at the head of a call, and what is shown then. A link is a definition with its arguments, which make the call, and with what waits for
/// How many eliminations wait for the call.
/// How many records deep a call's arguments are searched for what the call is stuck on.
/// How the next form came of a call.
/// What a definition does with its arguments.
/// Why a call gives way.
const TUPLES_DEEP: u32 = 2;
enum By {
impl Reader<'_, '_> {
pub(super) enum Fired {
pub(super) enum Sort {
pub(super) fn waiting(link: &Link) -> usize {
use antt_terms::syntax::{Tm, TmId};
use antt_text::readback::ByCases;
use antt_values::{Val, View};
use super::super::calls::{
use super::super::read::{Frame, Reader, Whnf};
use super::texts::{
}
}
}
}
}
};
};
