

















                    && !on.into_iter().any(|on| self.hangs_on_no_term(on))
                    let compared = built && !self.hangs_on_no_term(On::Blank(b));
                    more = true;
                    read.push((it.text, [it.tm, self.quote(met.cx, it.ty)]));
                    self.leave_undone(cx, text, compared)?;
                    self.tasks.in_vain.entry(b).or_insert(true);
                    self.will_not_come(b);
                    stay.push(waits);
                .filter(|&b| self.will_be_filled(b) && self.made_in(it.entry, b)),
                // (until a call has gone without a term, what waits unread has no excuse)
                continue;
                continue;
                Err(waits) => {
                if let (On::Blank(b), false) = (on, self.is_older(begun, on)) {
                if let Some(text) = text.filter(|_| in_vain && !self.waits_by_choice(b)) {
                its.is_some_and(|t| self.holds_text(text, t) && !self.holds_a_refused_call(t))
                let (&Origin { cx, text, .. }, built) = (self.origin(b), self.behind(b).is_some());
                let in_vain = on.any(|on| self.waits_in_vain(on, text, unread));
                let inside = self.inside_a_call(met.cx);
                let it = self.reading(met.cx, text, Some(Reads::Applied), false)?;
                let mut on = self.waits_for(b).into_iter().flatten();
                let tm = self.check_part(inside, text, ty)?;
                let ty = self.type_of_a_call(inside, text, met.call);
                let unread = (!built && !self.tasks.in_vain.is_empty()).then_some(cx);
                Ok(both) => read.push((it.text, both)),
                read.push((text, [it.tm, self.quote(met.cx, it.ty)]));
                read.push((text, [tm, self.quote(met.cx, ty)]));
                self.leave_undone(met.cx, it.text, false)?;
                self.leave_undone(met.cx, text, false)?;
                self.settle()?;
                self.take_as_written(b);
                }
                }
                }
            // (levels between which an equation waits are not free)
            all.filter(stands)
            for b in self.waiting_in(it) {
            for on in open {
            if by_its_goal && self.give_up_all_in(it) {
            if let Text::Call(_) | Text::Blank = self.tree[text] {
            if own && self.is_open(b) && self.made_in(it.entry, b) {
            if self.is_only_passed_over(it.text) {
            let marks = [it.from, it.to, self.mark()];
            let mut on = self.waits_for(b).into_iter().flatten();
            let mut open = Vec::new();
            let own = !on.any(|on| self.is_older(it.from, on));
            let tied = waiting.filter(|it| it.0.is_err()).flat_map(|it| it.3);
            let waiting = self.still_waiting(it.from).into_iter();
            match self.over_its_own(met, it)? {
            self.give_up_what_waits_in_vain(it)?;
            self.give_up_what_waits_in_vain(it)?;
            self.horizon_between(marks, Ends::AnEntry(Ending::Dropped))?;
            self.open_as_read(met.cx, ty, &mut open);
            self.role(b) == Role::StandIn && (self.waits_for(b).into_iter().flatten()).any(may_come)
            self.take_its_calls_as_written(it)?;
            self.tasks.lists[k].unsettled |= !settled;
            stay.extend(tied.filter(|&on| !self.is_older(it.from, on)));
            terms.iter().for_each(|&t| self.all_open(t, &mut open));
            || all.any(|(.., on, (_, its))| {
            }
            }
            }
            }
            }
            }
            }
            } else if self.infers(text) == Infers::No && !self.has_a_hole(text) {
            } else {
            })
        !all.is_empty()
        (met.entries()).all(|it| self.hinders_binding(met, it, true).is_none())
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if never(b)))
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.will_be_filled(b)))
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if waits(b)))
        (self.tasks.passed.iter()).any(|it| self.holds_text(text, it.met.e))
        )
        // (the last no that was passed is its own)
        all.extend(self.read_what_is_left(met)?);
        all.iter().for_each(|&b| self.will_not_come(b));
        for b in Vec::from_iter(self.calls_that_wait().filter(|b| b.0 >= it.from.blanks)) {
        for it in met.args.iter().flat_map(Arg::readings) {
        for it in met.entries() {
        for text in self.read_on_demand(met) {
        if !self.tasks.in_vain.is_empty() {
        if let Some(begun) = self.has_ended(met.cx).filter(|_| lacks_its_goal) {
        if let Some(k) = self.lists_around(met.cx) {
        let (b, out) = self.blank(cx, ty, self.tree.at(e), what, role);
        let (mut read, mut stay) = (Vec::new(), Vec::new());
        let (what, role) = (BlankOrigin::StandIn, Role::StandIn);
        let all = (it.from.blanks..self.mark().blanks).map(BlankId);
        let all = all.into_iter().map(|it| it.1);
        let all = self.waiting_in(it);
        let all = Vec::from_iter(all.filter(|it| self.m.terms.var(it[0]).is_none()));
        let by_types = tactic.by_hypotheses && tactic.reads == Reads::Applied;
        let for_another_reason = !self.hangs_on_no_term(On::Blank(b));
        let lacks_its_goal = refused && self.goal_is_open(met);
        let may_come = |on| !self.hangs_on_no_term(on) && !self.waits_in_vain(on, None, None);
        let mut all = self.over_their_own(met, since)?;
        let mut all = self.still_waiting(Mark::default()).into_iter();
        let mut more = true;
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut read = Vec::new();
        let never = |b| self.tasks.in_vain.contains_key(&b) && self.role(b) == Role::StandIn;
        let ran = (self.tasks.passed.last()).is_some_and(|it| it.met.e == met.e);
        let settled = ran && self.are_functions_of_their_blanks(met);
        let since = self.mark();
        let stands = |&b: &BlankId| self.is_open(b) && self.role(b) == Role::StandIn;
        let tactic = met.tactic(self);
        let tm = self.for_no_term(met.cx, met.e, ty).tm;
        let tm = self.under_lets(met.cx, Name(0), &all, false, tm);
        let waits = |b| {
        Ok(())
        Ok(())
        Ok(())
        Ok(Out::term(tm))
        Ok(read)
        Ok(read)
        out
        self.all_open(t, &mut open);
        self.drop_filling(b);
        self.own_are_gone(met, since, (stay, true))?;
        self.readings_end(met, lacks_its_goal && by_types)?;
        self.tasks.in_vain.insert(b, false);
        self.tasks.in_vain.insert(b, for_another_reason);
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        Vec::from_iter(
        while take(&mut more) && !self.nothing_waits() {
        }
        }
        }
        }
        }
        }
        }
        }
        };
    /// `by_its_goal`: what waits in an entry waits for the goal.
    /// A check in the text, or a part of its terms, is undecided, though it needs no term that is missing.
    /// A part of the term still waits to be built or let through.
    /// A placeholder for the text, which nothing will fill.
    /// A recursive call that waits for a blank of the entry will not be served.
    /// Each reading over its own blanks and levels, which go; `since`: so do the levels that were made from then on.
    /// goal never came.
    /// One that is no function of them stays as it is, and what it waits for stays open.
    /// The last terms, and the entries of a tactic that reads on demand.
    /// The placeholder for an inner call, under all its text, which is still checked. `refused`: its no was passed, or it lacks a term; else its
    /// What stands in the entry for work that waits.
    /// Whether the terms name what stands for a term that will not come.
    fn give_up_all_in(&mut self, it: &Reading) -> bool {
    fn give_up_what_waits_in_vain(&mut self, it: &Reading) -> Res {
    fn holds_a_refused_call(&self, text: TmId) -> bool {
    fn read_what_is_left(&mut self, met: &Met) -> Res<Typed> {
    fn take_its_calls_as_written(&mut self, it: &Reading) -> Res {
    fn waiting_in(&self, it: &Reading) -> Vec<BlankId> {
    fn will_not_come(&mut self, b: BlankId) {
    pub fn for_no_term(&mut self, cx: Cx, e: TmId, ty: Val) -> Out {
    pub fn holds_a_call_with_no_term(&mut self, terms: &[Tm]) -> bool {
    pub fn lacks_a_term(&mut self, t: Tm) -> bool {
    pub fn waits_for_no_call(&mut self, text: TmId, terms: &[Tm]) -> bool {
    pub(in crate::task) fn not_made(&mut self, met: &Met, ty: Val, refused: bool) -> Res<Out> {
    pub(super) fn are_functions_of_their_blanks(&mut self, met: &Met) -> bool {
    pub(super) fn over_their_own(&mut self, met: &Met, since: Mark) -> Res<Typed> {
    pub(super) fn readings_end(&mut self, met: &Met, by_its_goal: bool) -> Res {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Text of a call that goes into no term: it is read to its end and put to the kernel.
/// Texts, each with its term and type.
impl El<'_, '_> {
type Typed = Vec<(TmId, [Tm; 2])>;
use antt_tree::call::Reads;
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::{BlankId, Name, Tm, Val};
use crate::call::Infers;
use crate::task::{Arg, Met, Reading};
use crate::wait::{Ending, Ends, Mark, On, Origin, Role};
use crate::{Cx, El, Out, Res};
use std::mem::take;
}
