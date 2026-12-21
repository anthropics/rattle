// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls of a row, in turn.

use super::{Before, Lists};
use crate::task::{Came, Heard, Met, Row, Wanted, sight_of};
use crate::text::Rule;
use crate::unify::give_unit;
use crate::wait::{Because, Ending, Mark, On, Role, Speaks, Until, When};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::call::{Form, No, Reads};
use antt_tree::finding::TacticRefused;
use antt_tree::made::{NoteKind, OfACall, Shows};
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{BlankId, Set, Val};
use std::mem::take;
use std::rc::Rc;

/// A row on its way.
struct Turns {
    cx: Cx,
    e: TmId,
    goal: Goal,
    /// each with whether it is written in a row inside
    calls: Vec<(TmId, CallId, bool)>,
    /// the call in hand, and the first after which all list bare names alone
    next: usize,
    names_after: usize,
    number: u32,
    reserve: Option<TmId>,
    begun: Mark,
    /// since when the call in hand has not waited
    since: Mark,
    refused: Vec<Refused>,
    /// the recursive calls that were served in the lists
    served: Vec<usize>,
    /// if the call in hand holds a form and nothing else was open: what to go back to
    withdraws: Option<(crate::lift::Mark, crate::told::Mark)>,
}

/// Why a call gave no term.
#[derive(Clone)]
struct Refused {
    call: TmId,
    /// that call, or the inner call that said no
    met: Rc<Met>,
    heard: Heard,
}

impl Refused {
    fn is_inner(&self) -> bool {
        self.met.e != self.call
    }
}

enum Turn {
    Done(Out),
    Next(Box<Turns>),
}

impl El<'_, '_> {
    /// `e`: a row, or a call with lists alone that has a term in reserve.
    pub(in crate::task) fn first_of(
        &mut self,
        cx: Cx,
        e: TmId,
        goal: Goal,
        reserve: Option<TmId>,
    ) -> Res<Out> {
        let calls = self.calls_of_a_row(e, reserve.is_some())?;
        let more = |it: &(TmId, CallId, bool)| !self.lists_names_alone(it.1);
        let row = Turns {
            cx,
            e,
            goal,
            next: 0,
            names_after: calls.iter().rposition(more).unwrap_or(0),
            calls,
            number: self.row_begins(),
            reserve,
            begun: self.mark(),
            since: self.mark(),
            refused: Vec::new(),
            served: Vec::new(),
            withdraws: None,
        };
        self.in_turn(row.number, |_| Ok(Turn::Next(Box::new(row))))
    }

    /// `inside`: it is the first term of a call, so the calls of a row count as written in a row inside.
    fn calls_of_a_row(&mut self, e: TmId, inside: bool) -> Res<Vec<(TmId, CallId, bool)>> {
        let (mut calls, mut work) = (Vec::new(), vec![(e, u32::from(inside))]);
        while let Some((t, depth)) = work.pop() {
            let refuse = TacticRefused::NoCallWithListsAlone.at(self.tree.at(t));
            let call = match self.tree[t] {
                Text::Call(call) if self.is_a_call_with_lists_alone(t) => call,
                _ => return Err(refuse),
            };
            self.mark_read(t);
            if self.met(t, call)?.0.form != Form::FirstOf {
                calls.push((t, call, depth > 1));
                continue;
            }
            let from = work.len();
            for &list in &self.tree[self.tree[call].args] {
                self.takes_apart(list);
                work.extend(self.listed(list).into_iter().map(|it| (it.0, depth + 1)));
            }
            if work.len() == from {
                return Err(refuse);
            }
            work[from..].reverse();
        }
        Ok(calls)
    }

    fn lists_names_alone(&self, call: CallId) -> bool {
        let all = self.tree[self.tree[call].args].iter();
        all.flat_map(|&list| self.listed(list))
            .all(|(t, _)| match self.tree[t] {
                Text::Back(t) => self.is_a_bare_name(t),
                _ => self.is_a_bare_name(t),
            })
    }

    /// The numbers go on through the runs, so that no machine of an earlier run is taken.
    fn row_begins(&mut self) -> u32 {
        self.tasks.answers.rows += 1;
        let number = self.tasks.answers.rows;
        self.tasks.rows.push(Row {
            number,
            answers: Some(Vec::new()),
            earlier: 0,
            told: false,
            tasks: Vec::new(),
        });
        number
    }

    /// Its answers serve the next run only all together, since each call has built on those before it. To end it again does nothing.
    fn row_ends(&mut self, number: u32, at_its_end: bool) {
        let rows = &mut self.tasks.rows;
        if let Some(k) = rows.iter().rposition(|it| it.number == number) {
            let row = rows.remove(k);
            if let Some(all) = row.answers.filter(|_| at_its_end) {
                self.tasks.answers.keep(all, row.told);
            }
            self.tactics.row_ends(number);
        }
    }

    /// `first`, and the turns that follow it.
    fn in_turn(&mut self, number: u32, first: impl FnOnce(&mut Self) -> Res<Turn>) -> Res<Out> {
        self.m.meter.probe();
        let mut turn = first(self);
        loop {
            turn = match turn.inspect_err(|_| self.row_ends(number, false))? {
                Turn::Done(out) => return Ok(out),
                Turn::Next(row) => self.when_all_in_reach_is_known(row),
            }
        }
    }

    fn call_in_hand(&mut self, row: &Turns) -> Res<(Met, Vec<(usize, TmId)>)> {
        let (e, call, _) = row.calls[row.next];
        let goal = (!self.met(e, call)?.1.states).then_some(row.goal);
        let (mut met, lists) = self.begin_call(row.cx, e, call, goal)?;
        (met.row, met.stands.tried) = (Some(row.number), true);
        Ok((met, lists))
    }

    /// A no is passed over, so what may prove a side condition is waited for before the lists can decide anything.
    fn when_all_in_reach_is_known(&mut self, row: Box<Turns>) -> Res<Turn> {
        if row.next == row.calls.len() {
            let no = self.to_be_told(&row);
            return self.ends_refused(row, no);
        }
        if self.nothing_open() {
            return self.read_and_make(row);
        }
        // (a blank at a type with one element holds up no row)
        for on in self.open_now() {
            if let On::Blank(b) = on {
                self.unwatched(|el| give_unit(el, b));
            }
        }
        self.settle()?;
        let (cx, ty, number) = (row.cx, row.goal.ty, row.number);
        let met = Rc::new(self.call_in_hand(&row)?.0);
        let (call, goal) = ((met.e, met.call), met.goal);
        if self.holds_up_its_text(cx, met.call, goal).is_some() {
            let go = move |el: &mut El| el.in_turn(number, |el| el.read_and_make(row));
            return (self.once_it_may_be_read(cx, call, goal, ty, go)).map(Turn::Done);
        }
        if self.variables_wait_for(&met).is_none() {
            return self.read_and_make(row);
        }
        let barred = met.tactic(self).by_hypotheses && self.passes_over_nothing(&met);
        let speaks = match barred {
            true => Speaks::Refuses,
            false => Speaks::ByWhatIsKnown,
        };
        let (it, sees, at) = (met.clone(), sight_of(&met), self.tree.at(met.e));
        let until = Until::Asked(Box::new(move |el| el.variables_wait_for(&it)));
        let out = self.wait_seeing(cx, ty, at, (until, Some(sees)), speaks, move |el, when| {
            let too_soon = when == When::Last && el.ending() == Ending::TooSoon;
            el.in_turn(number, |el| {
                match too_soon.then(|| el.variables_wait_for(&met)).flatten() {
                    Some(open) => Err(el.waits_in_the_end(cx, call, goal, open)),
                    None => el.read_and_make(row),
                }
            })
        });
        out.map(Turn::Done)
    }

    /// The call in hand with its lists read. `unmade`: the call is not made, and these entries are not read again.
    fn read_in_a_row(&mut self, row: &mut Turns, unmade: Option<Vec<TmId>>) -> Res<Rc<Met>> {
        let ((mut met, lists), tried) = (self.call_in_hand(row)?, unmade.is_none());
        let begun = Before {
            mark: met.begun,
            read: self.read.mark(),
            entries: self.tasks.entries.len() as u32,
            forms: self.forms_lifted(),
            given_up: self.jobs_given_up(),
            not_read: self.tasks.not_read.len(),
            passed: self.tasks.passed.len(),
            calls: self.matches.calls_met(),
        };
        let decides = !(self.nothing_open() || self.lists_names_alone(met.call));
        let watched = decides.then(|| self.watch(met.begun));
        let goal = Some(row.goal.ty).filter(|&it| tried && self.first_open(it).is_none());
        self.tasks.lists.push(Lists {
            dropped: !tried,
            notes: Vec::new(),
            checked: unmade.unwrap_or_default(),
            asked: Vec::new(),
            call: met.e,
            cx: row.cx,
            goal,
            tried,
            nested: row.calls[row.next].2,
            begun,
            watched,
            entries: Vec::new(),
            reading: None,
            shown: Vec::new(),
            unsettled: false,
        });
        met.lists = self.tasks.lists.len() as u32;
        let (inside, tactic, from) = (self.in_its_lists(&met), met.tactic(self), met.begun);
        let read = self.in_these_lists(met.place(), |el| match tried {
            true => el.read_lists(inside, &mut met, lists, (tactic.reads, Some(tactic))),
            false => el.by_a_choice([from; 3], |el| {
                el.read_lists(inside, &mut met, lists, (Reads::OfTheRest, None))
            }),
        });
        watched.inspect(|&it| self.is_read_to_its_end(it));
        row.served.extend(met.served.clone());
        row.since = met.read;
        read.map(|()| Rc::new(met))
    }

    /// `f` works on the call of these lists, and what it solves counts as solved by them.
    fn in_these_lists<T>(&mut self, k: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.told.in_hand.replace(self.tasks.lists[k].call);
        let found = match self.tasks.lists[k].watched {
            Some(it) => self.watch_too(it, f),
            None => f(self),
        };
        self.told.in_hand = outer;
        found
    }

    fn read_and_make(&mut self, mut row: Box<Turns>) -> Res<Turn> {
        let form = |t| matches!(self.tree[t], Text::Unfold(..));
        let holds_a_form = self.group_holds(crate::text::UNFOLD)
            && self.find_text(row.calls[row.next].0, form).is_some();
        let alone = holds_a_form && self.nothing_else_is_open();
        row.withdraws = alone.then(|| (self.lifts_mark(), self.told.mark()));
        // (other terms that were woken with the row come after its text)
        let now = self.mark();
        let met = self.before_the_woken([now; 2], |el| el.read_in_a_row(&mut row, None))?;
        let Some(first) = self.in_these_lists(met.place(), |el| el.waits(&met))? else {
            return self.make_in_a_row(row, &met, When::Ready);
        };
        row.withdraws = None;
        let (ty, number) = (row.goal.ty, row.number);
        let go = move |el: &mut El, met: &Rc<Met>, when| {
            row.since = el.mark();
            el.in_turn(number, |el| el.make_in_a_row(row, met, when))
        };
        (self.waits_to_be_made(met, ty, (first, false), go)).map(Turn::Done)
    }

    fn make_in_a_row(&mut self, mut row: Box<Turns>, met: &Rc<Met>, when: When) -> Res<Turn> {
        let k = met.place();
        if self.tasks.lists[k].dropped {
            return self.ends_with_no_term(row, Some(met));
        }
        let (calls, served) = (self.tasks.lists[k].begun.calls, self.tasks.served.len());
        let (mut told, met_later) = (self.calls_that_are_told(calls), self.matches.calls_met());
        // (the entries of a call that is gone past end as dropped text)
        let came = match self.is_gone_past(met) {
            true => Came::Unmade,
            false => self.in_these_lists(k, |el| el.make(met, when))?,
        };
        let (by, heard) = match (came, self.first_no(k).cloned()) {
            (Came::Term(out, ty), _) => return self.has_served(row, met, (out, ty)),
            (_, Some(first)) if self.have_decided_outside(k) => {
                self.drop_lists(&mut row, met)?;
                return Err(self.for_good(&first.met, first.heard));
            }
            (_, Some(first)) if self.has_ended(row.cx).is_none() => (first.met, first.heard),
            (Came::No(heard), None) => (met.clone(), heard),
            _ => return self.ends_with_no_term(row, Some(met)),
        };
        let no = Refused {
            call: met.e,
            met: by,
            heard,
        };
        let own = !no.is_inner();
        if own && self.stops_the_row(met, &no.heard) {
            return self.stops_at(row, no);
        }
        // (what the tactic chose for the blanks of a recursive call is forgotten, and what types forced stays)
        if own && self.matches.calls_met() > calls {
            told.extend(self.calls_that_were_told(met_later));
            let mut here = Set::default();
            self.tree.walk(met.e, |t| here.insert(t));
            told.retain(|it| here.contains(&it.0));
            let stays = |e, tm| told.iter().any(|it| (it.0, it.1) == (e, tm));
            let chosen = |e, tm| here.contains(&e) && !stays(e, tm);
            (self.matches).forget_calls(calls, row.since == met.read, chosen);
            told.iter().for_each(|it| self.are_not_told(it.1, &it.2));
