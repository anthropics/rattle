// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call tries before it refuses: means that could lose or change a proof if they came first.

use super::Means;
use super::course::{AtHand, Call, Ended, Found};
use super::words::Tried;
use crate::matcher::HeldBack;
use crate::no::Res;
use crate::tc::{Tc, not_too_deep, within};
use antt_tree::call::Follows;
use antt_values::{Binder, Node, Tm, Val};
use std::rc::Rc;

/// The share of each later search.
const A_SEARCH: u64 = 500_000;
/// The steps of a last try, and those at which a later search that runs past its share is broken off.
const A_LAST_TRY: u64 = 1_000_000;
/// The steps in which the goal is written out.
const TO_WRITE_OUT: u64 = 100_000;

type Came = Res<Option<Found>>;

/// The bound of a later search is told only if there was none.
fn tells(tried: &mut Tried, ended: Ended, may: Means) {
    if tried.met().is_none() {
        tried.notes(ended, may.unknowns);
    }
}

impl Call<'_, '_, '_> {
    /// `Tc::a_later_step`, with the call in hand.
    fn a_later_step(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> Came) -> Came {
        let tc = &*self.tc;
        let (steps, doing, notes) = (tc.for_a_step(steps), tc.doing.clone(), tc.notes.len());
        let done = not_too_deep(self, |it| it.tc, |it| within(it, |it| it.tc, steps, work));
        self.tc.doing = doing;
        if done.is_none() {
            self.tc.notes.truncate(notes);
            self.tc.matcher.cut_short.set(true);
        }
        done.flatten().unwrap_or(Ok(None))
    }

    /// One search, on the share of a later one.
    fn once_more(&mut self, goal: Val, may: Means, tried: &mut Tried) -> Came {
        self.gives(Some(self.share(A_SEARCH)));
        let came = self.searches(goal, self.depth, may)?;
        Ok(came
            .map_err(|it| tells(tried, it, may))
            .ok()
            .map(|it| (it, "")))
    }

    /// One of the searches at the end of an attempt: whether it reads under binders, and numerals as successors.
    fn a_later_search(
        &mut self,
        [second, peels]: [bool; 2],
        tried: &mut Tried,
        work: impl FnOnce(&mut Self, &mut Tried) -> Came,
    ) -> Came {
        let (was, mut ended) = ((self.rules.rounds.second, self.rules.rewrites), false);
        self.puts(AtHand::Listed);
        (self.rules.rounds.second, self.rules.rewrites) = (second, false);
        self.rules.search.peels = peels;
        let came = self.a_later_step(self.share(A_LAST_TRY), |call| {
            let came = work(call, tried);
            ended = true;
            came
        });
        tried.cut_short |= !ended;
        (self.rules.rounds.second, self.rules.rewrites) = was;
        self.rules.search.peels = false;
        self.puts(AtHand::Facts);
        came
    }

    /// None has what later means put at hand, or fits a rule twice.
    fn later_searches(&mut self, goal: Val, tried: &mut Tried) -> Came {
        let mut may = Means {
            fits_once: true,
            ..Means::default()
        };
        let once = |may| move |call: &mut Self, tried: &mut Tried| call.once_more(goal, may, tried);
        if tried.second_fit_ran_out
            && let found @ Some(_) = self.a_later_search([true, false], tried, once(may))?
        {
            return Ok(found);
        }
        may.records = true;
        if self.rules.search.met_a_numeral.get()
            && let found @ Some(_) = self.a_later_search([true, true], tried, once(may))?
        {
            return Ok(found);
        }
        if !self.rules.search.met.refl {
            return Ok(None);
        }
        (may.unknowns, may.refl_settles) = (true, true);
        self.a_later_search([false; 2], tried, |call, tried| {
            if let found @ Some(_) = call.once_more(goal, may, tried)? {
                return Ok(found);
            }
            may.records = false;
            let unknowns = false;
            let tries = [Means { unknowns, ..may }, may];
            let came = call.looks_for_an_empty_type(goal, call.share(A_SEARCH), &tries)?;
            if let Err(Some((ended, unknowns))) = came {
                tells(tried, ended, Means { unknowns, ..may });
            }
            Ok(came.ok())
        })
    }

    /// `work` on rules of its own, which stay if it gives a proof. `Err`: whether a fit at what a clause has left was wanted.
    fn anew(
        &mut self,
        steps: u64,
        [late, fired]: [bool; 2],
        work: impl FnOnce(&mut Self) -> Came,
    ) -> Res<Result<Found, bool>> {
        let mut rules = self.fresh_rules();
        rules.late = Some(Rc::new(HeldBack::new(late)));
        rules.at_what_fired = Rc::new(HeldBack::new(fired));
        rules.search.keeps_the_listed = !late;
        let first = std::mem::replace(&mut self.rules, rules);
        let kept = std::mem::take(&mut self.kept);
        let (notes, fails) = (self.tc.notes.len(), self.asked.goal_fails);
        (self.asked.spent, self.asked.more.on) = ([0; 2], late);
        self.tc.counts_anew();
        let came = self.a_later_step(steps, work);
        self.asked.goal_fails = fails;
        if let Some(found) = came? {
            return Ok(Ok(found));
        }
        self.tc.notes.truncate(notes);
        self.kept = kept;
        let its = std::mem::replace(&mut self.rules, first);
        Ok(Err(its.at_what_fired.wanted.get()))
    }

    fn whole_again(&mut self, goal: Val) -> Came {
        match self.attempt(goal)? {
            Ok(found) => Ok(Some(found)),
            Err(mut tried) => self.later_searches(goal, &mut tried),
        }
    }

    /// After the first attempt. With a proof, `self.rules` are those of the attempt that found it.
    pub fn before_refusing(&mut self, goal: Val, tried: &mut Tried) -> Came {
        if let found @ Some(_) = self.later_searches(goal, tried)? {
            return Ok(found);
        }
        if self.asked.goal_fails {
            return Ok(None);
        }
        let (more, last) = (self.asked.more.wanted.get(), self.asked.last.wanted.get());
        let late = more || (self.rules.late.as_ref()).is_some_and(|it| it.wanted.get());
        // (no later attempt, if every refusal of `grind` was final)
        if more || !self.asked.refused {
