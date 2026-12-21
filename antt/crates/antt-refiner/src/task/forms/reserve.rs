// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term that is tried while another is held ready (s4 R4.13.9).

use crate::text::Rule;
use crate::wait::{Because, Ending, Ends, Mark, Role};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::Finding;
use antt_tree::finding::Matter;
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{BlankId, Val};

impl El<'_, '_> {
    /// At a goal that is known, or beside a hole.
    pub(in crate::task) fn or_else(
        &mut self,
        cx: Cx,
        e: TmId,
        call: CallId,
        goal: Goal,
    ) -> Res<Out> {
        let &[first, reserve] = &self.tree[self.tree[call].args] else {
            let what = "a tactic with a term in reserve takes two terms";
            return Err(Finding::internal(self.tree.at(e), what));
        };
        let (inside, served) = (self.inside_a_call(cx), self.tasks.served.len());
        let goal = Goal {
            want: false,
            ..goal
        };
        let out = match self.is_a_call_with_lists_alone(first) {
            true => self.first_of(inside, first, goal, Some(reserve)),
            false => self.try_with_a_reserve(inside, [first, reserve], goal),
        }?;
        let tm = self.named_if_large(cx, e, goal.ty, out.tm, [served..usize::MAX, 0..0])?;
        Ok(if tm == out.tm { out } else { Out::term(tm) })
    }

    fn try_with_a_reserve(&mut self, cx: Cx, [first, reserve]: [TmId; 2], goal: Goal) -> Res<Out> {
        self.tasks.kept.push(false);
        let number = self.tasks.kept.len();
        let tried = self.with_standing(cx, |it| {
            (it.tried, it.reserve, it.in_a_try, it.lists) = (true, true, number as u32, 0)
        });
        let (since, forms, trial) = (self.mark(), self.forms_lifted(), self.begin_trial());
        let mut found = self.check(tried, first, goal);
        let in_vain =
            |el: &Self, it: &Res<Out>| it.as_ref().is_err_and(|no| el.has_looked_in_vain(no));
        // (a fault in what was read is told)
        if found.is_ok() || in_vain(self, &found) {
            found = (self.horizon(since, Ends::AnEntry(Ending::Tried))).and(found);
        }
        if in_vain(self, &found) {
            found = self.levels_hold(since).and(found);
        }
        let stays = self.has_a_hole(first) || self.has_lifted_a_form(forms, first);
        if in_vain(self, &found) && !stays && self.nothing_waits_since(since) {
            self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
            self.pass_over(first, Rule::Reserve);
            return self.check(cx, reserve, goal);
        }
        self.tasks.kept[number - 1] = true;
        let out = self.keep_with(trial, found).inspect_err(|no| {
            if let Matter::ByATactic { answer, .. } = no.matter {
                self.make_final(answer);
            }
        })?;
        self.leave_in_reserve(cx, reserve, goal.ty, since)?;
