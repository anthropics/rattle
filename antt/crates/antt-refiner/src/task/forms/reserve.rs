








                return Err(self.as_it_was_said(it));
                return Err(self.has_no_goal(it.e, it.call, it.tactic(self)));
                self.make_final(answer);
                t = head;
            && !blanks.any(|b| self.is_open(b) && self.role(b) == Role::StandIn)
            && !self.is_in_a_recursive_call(text)
            (it.tried, it.reserve, it.in_a_try, it.lists) = (true, true, number as u32, 0)
            ..goal
            _ => false,
            false => self.try_with_a_reserve(inside, [first, reserve], goal),
            found = (self.horizon(since, Ends::AnEntry(Ending::Tried))).and(found);
            found = self.levels_hold(since).and(found);
            if let Matter::ByATactic { answer, .. } = no.matter {
            if let Some(it) = passed.find(|it| self.holds_text(call, it.met.e)) {
            if let Some(it) = unmade.find(|it| self.holds_text(call, it.e)) {
            let both = [self.check_part(cx, text, ty)?, self.quote(cx, ty)];
            let cx = self.with_standing(cx, |it| it.aside = true);
            let mut passed = self.tasks.passed.iter();
            let mut unmade = self.tasks.unmade.iter();
            let what = "a tactic with a term in reserve takes two terms";
            matches!(tree[t], Text::Sibling(_))
            return Err(Finding::internal(self.tree.at(e), what));
            return Ok(());
            return self.check(cx, reserve, goal);
            self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
            self.owe_term(cx, both, self.tree.at(text), true);
            self.pass_over(first, Rule::Reserve);
            Text::Call(call) => tree[tree[call].args].iter().any(|it| left.contains(it)),
            true => self.first_of(inside, first, goal, Some(reserve)),
            want: false,
            while let Text::App(head, _) | Text::Section(head, _) = tree[t] {
            |el: &Self, it: &Res<Out>| it.as_ref().is_err_and(|no| el.has_looked_in_vain(no));
            }
            }
            }
            }
        !(self.stands(cx).in_a_type || self.in_an_entry(cx) || self.standing(cx).aside)
        &mut self,
        &mut self,
        // (a fault in what was read is told)
        call: CallId,
        calls.any(|t| self.holds_text(t, text))
        cx: Cx,
        cx: Cx,
        e: TmId,
        for call in (0..tree.tms()).map(TmId::new).filter(|&t| holds(t)) {
        goal: Goal,
        if found.is_ok() || in_vain(self, &found) {
        if in_vain(self, &found) && !stays && self.nothing_waits_since(since) {
        if in_vain(self, &found) {
        if self.has_a_hole(text) && !self.spares_a_hole(cx, text, since) {
        let &[first, reserve] = &self.tree[self.tree[call].args] else {
        let (inside, served) = (self.inside_a_call(cx), self.tasks.served.len());
        let (since, forms, trial) = (self.mark(), self.forms_lifted(), self.begin_trial());
        let all = (0..tree.tms()).map(TmId::new);
        let goal = Goal {
        let holds = |t: TmId| match tree[t] {
        let in_vain =
        let left = Vec::from_iter(self.read.in_reserve().filter(|&t| self.has_a_hole(t)));
        let mut blanks = (since.blanks..self.mark().blanks).map(BlankId);
        let mut calls = all.filter(|&t| self.names_a_member(t) && recurs(t));
        let mut found = self.check(tried, first, goal);
        let number = self.tasks.kept.len();
        let out = match self.is_a_call_with_lists_alone(first) {
        let out = self.keep_with(trial, found).inspect_err(|no| {
        let recurs = |mut t: TmId| {
        let stays = self.has_a_hole(first) || self.has_lifted_a_form(forms, first);
        let tm = self.named_if_large(cx, e, goal.ty, out.tm, [served..usize::MAX, 0..0])?;
        let tree = self.tree;
        let tree = self.tree;
        let tried = self.with_standing(cx, |it| {
        Ok(())
        Ok(())
        Ok(if tm == out.tm { out } else { Out::term(tm) })
        Ok(out)
        self.leave_in_reserve(cx, reserve, goal.ty, since)?;
        self.pass_over(text, Rule::Reserve);
        self.standing(cx).reserve && self.no_of(no).is_some()
        self.tasks.kept.push(false);
        self.tasks.kept[number - 1] = true;
        since: Mark,
        text: TmId,
        ty: Val,
        }
        }
        }
        }
        }
        });
        })?;
        };
        };
        };
        };
        }?;
    ) -> Res {
    ) -> Res<Out> {
    /// At a goal that is known, or beside a hole.
    /// In a plain body, where all that serves has its term.
    /// Of a group none of whose holes was met: a hole in reserve is not spared beside a call in lists that gave no term.
    /// The refusal may have the term around undone, so what is written before it has to be read now.
    /// The text is not needed, since what was read from the mark on serves. A hole in it is shown, unless it can hide nothing.
    fn is_in_a_recursive_call(&self, text: TmId) -> bool {
    fn spares_a_hole(&self, cx: Cx, text: TmId, since: Mark) -> bool {
    fn try_with_a_reserve(&mut self, cx: Cx, [first, reserve]: [TmId; 2], goal: Goal) -> Res<Out> {
    pub fn may_be_given_up(&self, cx: Cx, no: &Finding) -> bool {
    pub(in crate::task) fn leave_in_reserve(
    pub(in crate::task) fn no_hole_is_spared_past_a_no(&self) -> Res {
    pub(in crate::task) fn or_else(
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A term that is tried while another is held ready (s4 R4.13.9).
impl El<'_, '_> {
use antt_tree::finding::Matter;
use antt_tree::Finding;
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{BlankId, Val};
use crate::text::Rule;
use crate::wait::{Because, Ending, Ends, Mark, Role};
use crate::{Cx, El, Goal, Out, Res};
}
