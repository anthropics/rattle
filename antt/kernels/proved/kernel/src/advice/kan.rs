// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[derive(Default)]
pub struct State {
    /// how deep the searches for a ground tree are nested; of the outermost, its start and the trial around it
    depth: u32,
    began: u64,
    outer: u64,
    /// the work at which the next may begin, and how often its allowance has doubled
    from: u64,
    doubled: u32,
    not_ground: std::collections::BTreeSet<(u64, u64)>,
}

impl State {
    pub fn begin_task(&mut self) {
        *self = State::default();
    }
}

#[inline(always)]
pub fn is_leaf(v: T) -> bool {
    matches!(tag(v), NAT | BIG) || tag(v) == CON && len(v) == 0
}

/// Whether to compute a composite all the way down, which is a trial. After one that was in vain, as much other work is done first.
#[inline(always)]
pub fn begin_grounding(a: &mut Advice, cap: T) -> bool {
    if is_leaf(cap) {
        return true;
    }
    if a.kan.depth == 0 {
        if a.spent < a.kan.from {
            return false;
        }
        (a.kan.began, a.kan.outer) = (a.spent, begin_trial(a, 1 << (14 + a.kan.doubled.min(36))));
    }
    a.kan.depth += 1;
