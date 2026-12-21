// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clocks, marks, and looks at a type.

use super::Costly;
use crate::tc::Tc;
use antt_refiner::{has_one_element_at_sight, is_a_statement_at_sight, may_hold_data};
use antt_values::{Cx, Held, Map, Val};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// The steps for which a costly means is available in one attempt.
const PAID: u64 = 1_000_000;
/// The steps of a look at a type.
const A_LOOK: u64 = 1_000;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// of each costly means, the count of steps at its first use
    clocks: [Option<u64>; 3],
    /// what looks have shown, by question, type, the symbols that hold and [`Tc::moves_in`]
    seen: Map<(Sight, Val, Held, u32), bool>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Sight {
    Statement,
    OneElement,
    Data,
}

impl Tc<'_, '_> {
    /// Starts the clock of the means at its first use; false, with `cut_short` raised, once it has run out.
    pub fn is_still_paid(&mut self, it: Costly) -> bool {
        let now = self.steps();
        let began = *self.matcher.marks.clocks[it as usize].get_or_insert(now);
        let paid = now.saturating_sub(began) <= PAID;
        self.matcher.cut_short.update(|was| was || !paid);
        paid
    }

    /// Resets all three clocks.
    pub fn counts_anew(&mut self) {
        self.matcher.marks.clocks = [None; 3];
    }

    /// `cut_short`, `other_roads.wanted` and `spared_less`, in this order; and `met_a_bound`.
    pub fn marks(&self) -> ([bool; 3], bool) {
        let it = &self.matcher;
        let cells = [&it.cut_short, &it.other_roads.wanted, &it.spared_less];
        (cells.map(|it| it.get()), self.met_a_bound)
    }

    /// Sets those four.
    pub fn put_back(&mut self, (had, cut): ([bool; 3], bool)) {
        let it = &self.matcher;
        it.cut_short.set(had[0]);
        it.other_roads.wanted.set(had[1]);
        it.spared_less.set(had[2]);
        self.met_a_bound = cut;
    }

