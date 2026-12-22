














            has_one_element_at_sight(tc.m, cx, ty)
            is_a_statement_at_sight(tc.m, cx, ty)
            None => !is_a_statement_at_sight(tc.m, cx, goal),
            return known;
            Some(_) => may_hold_data(tc.m, cx, goal),
        &mut self,
        (cells.map(|it| it.get()), self.met_a_bound)
        (cx, ty): (Cx, Val),
        done
        done.unwrap_or_else(|it| resume_unwind(it))
        if let Some(&known) = self.matcher.marks.seen.get(&key) {
        it.cut_short.set(had[0]);
        it.other_roads.wanted.set(had[1]);
        it.spared_less.set(had[2]);
        let (began, clocks) = (self.steps(), self.matcher.marks.clocks);
        let (cx, goal) = (self.cx, self.goal);
        let asked = std::mem::replace(&mut self.asks_nothing_new, true);
        let began = *self.matcher.marks.clocks[it as usize].get_or_insert(now);
        let cells = [&it.cut_short, &it.other_roads.wanted, &it.spared_less];
        let done = catch_unwind(AssertUnwindSafe(work));
        let done = catch_unwind(AssertUnwindSafe(|| work(self)));
        let done = done.unwrap_or_else(|it| resume_unwind(it));
        let had = self.marks();
        let it = &self.matcher;
        let it = &self.matcher;
        let key = (what, ty, cx.held(), self.moves_in(ty));
        let now = self.steps();
        let paid = now.saturating_sub(began) <= PAID;
        let seen = self.a_look(A_LOOK, look).unwrap_or(what == Sight::Data);
        let took = self.steps() - began;
        let work = || self.for_words(|tc| tc.a_later_step(steps, work));
        look: impl FnOnce(&mut Self) -> bool,
        paid
        seen
        self.asks_nothing_new = asked;
        self.at_sight(Sight::Data, (cx, goal), |tc| match tc.ends(goal) {
        self.at_sight(Sight::OneElement, (cx, ty), |tc| {
        self.at_sight(Sight::Statement, (cx, ty), |tc| {
        self.gives_back(took);
        self.m.holds_beside(size_of_val(&(key, seen)));
        self.matcher.cut_short.update(|was| was || !paid);
        self.matcher.marks.clocks = [None; 3];
        self.matcher.marks.clocks = clocks.map(|it| Some(it? + took));
        self.matcher.marks.seen.insert(key, seen);
        self.met_a_bound = cut;
        self.put_back(had);
        what: Sight,
        }
        })
        })
        })
    ) -> bool {
    /// (`Tc::gives_back`) and do not count on the clocks.
    /// `antt_refiner::has_one_element_at_sight`; false if the look breaks off.
    /// `antt_refiner::is_a_statement_at_sight`; false if the look breaks off.
    /// `cut_short`, `other_roads.wanted` and `spared_less`, in this order; and `met_a_bound`.
    /// of each costly means, the count of steps at its first use
    /// Resets all three clocks.
    /// Runs work that serves a message: those four are afterward as before.
    /// Runs work that serves a note, as [`Tc::for_words`] around `Tc::a_later_step`, under `asks_nothing_new`. Its steps are given back
    /// Sets those four.
    /// Starts the clock of the means at its first use; false, with `cut_short` raised, once it has run out.
    /// What a look shows of the type, or else, if it breaks off, what is taken for granted.
    /// what looks have shown, by question, type, the symbols that hold and [`Tc::moves_in`]
    /// Whether the call's goal may carry data: a path by `antt_refiner::may_hold_data`, any other goal if it is no statement; true if the look breaks off.
    clocks: [Option<u64>; 3],
    Data,
    fn at_sight(
    OneElement,
    pub fn counts_anew(&mut self) {
    pub fn for_a_note<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn for_words<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
    pub fn gives_a_value(&mut self) -> bool {
    pub fn is_a_statement(&mut self, cx: Cx, ty: Val) -> bool {
    pub fn is_still_paid(&mut self, it: Costly) -> bool {
    pub fn marks(&self) -> ([bool; 3], bool) {
    pub fn put_back(&mut self, (had, cut): ([bool; 3], bool)) {
    pub(super) fn has_one_element(&mut self, cx: Cx, ty: Val) -> bool {
    seen: Map<(Sight, Val, Held, u32), bool>,
    Statement,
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Clocks, marks, and looks at a type.
/// The steps for which a costly means is available in one attempt.
/// The steps of a look at a type.
/// What this file keeps for a call.
const A_LOOK: u64 = 1_000;
const PAID: u64 = 1_000_000;
enum Sight {
impl Tc<'_, '_> {
pub(super) struct Kept {
use antt_refiner::{has_one_element_at_sight, is_a_statement_at_sight, may_hold_data};
use antt_values::{Cx, Held, Map, Val};
use crate::tc::Tc;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use super::Costly;
}
}
}
