// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unfoldings of a value.

use super::Way;
use crate::tc::{Tc, UNITS};
use antt_values::{DefId, Kind, Map, Tag, Val};
use std::rc::Rc;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// the ways from values, as far as they have been followed, each with [`Tc::moves_in`] at its making
    ways: Map<Val, (Rc<Way>, u32)>,
}

/// The steps after which a value is computed outright.
const LONG: u64 = 2_000;

impl Way {
    fn new() -> Way {
        Way {
            calls: Vec::new(),
            over: vec![(Val::NONE, 0, 0)],
            kept: 1,
            end: None,
            by_name: Default::default(),
        }
    }

    /// The definition of call `k`, and its number of frames, arguments included.
    pub(super) fn name(&self, tc: &Tc, k: usize) -> (u32, usize) {
        let (call, at) = self.calls[k];
        (tc.m.aux(call), tc.m.parts(call).len() - 1 + self.over[at].2)
    }
}

impl Tc<'_, '_> {
    /// Computes until the value is a head form or has a folded call at its head.
    pub fn fold(&mut self, v: Val) -> Val {
        let mut v = self.m.open(v);
        while v.waits() && self.head_of(v).tag() != Tag::Call {
            v = self.m.step(v);
            v = self.m.open(v);
        }
        v
    }

    /// One unfolding of a folded call, then [`Tc::fold`]. A sealed constant and the definition that holds its body count as one call.
    pub fn unfolding(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let by_steps = self.within(LONG, |tc| {
            let holder = tc.called(v).and_then(|d| tc.holder(d));
            let mut next = v;
            loop {
                next = tc.m.step(next);
                next = tc.fold(next);
                if holder.is_none() || tc.called(next) != holder {
                    return next;
                }
            }
        });
        by_steps.unwrap_or_else(|| self.m.force(v))
    }

    /// Extends the way from `v`, which stands under the frame `over` and those outside it. At a call: pushes it, sets `kept` to the length of `over`, and gives
    /// `None`. Else gives the head form of the whole. `of` is a value equal to `v` from which the machine may compute afresh if stepping runs long.
    pub fn down(&mut self, way: &mut Way, (v, of): (Val, Val), over: usize) -> Option<Val> {
        let (mut v, mut at) = (v, over);
        let (began, mut long) = (self.steps(), LONG);
        loop {
            if self.steps() - began > long {
                // (each run has four times the work that went before, so all of them cost a small multiple of the one that serves)
                long *= 4;
                if let Some(form) = self.m.force_directly(of, self.more(long) * UNITS) {
                    way.over.truncate(way.kept);
                    (v, at) = (form, over);
                }
            }
            self.m.tick();
