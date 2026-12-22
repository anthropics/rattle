











                    (v, at) = (form, over);
                    _ => 1,
                    Kind::App => self.m.parts(v).len() - 1,
                    return next;
                    way.over.truncate(way.kept);
                (v, at) = (self.m.part(v, 0), way.over.len() - 1);
                (v, at) = (self.m.replay(frame, v), outside);
                // (each run has four times the work that went before, so all of them cost a small multiple of the one that serves)
                if holder.is_none() || tc.called(next) != holder {
                if let Some(form) = self.m.force_directly(of, self.more(long) * UNITS) {
                let (frame, outside, _) = way.over[at];
                let own = match self.m.kind(v) {
                long *= 4;
                next = tc.fold(next);
                next = tc.m.step(next);
                return None;
                return Some(v);
                return;
                v = self.m.replay(v, on);
                v = self.m.step(v);
                way.calls.push((v, at));
                way.kept = way.over.len();
                way.over.push((v, at, way.over[at].2 + own));
                way.over.truncate(at.max(way.kept));
                }
                }
                };
            (call, at) = way.calls.pop().expect("a call");
            (v, at) = (self.m.replay(frame, v), outside);
            + size_of_val(way.over.get(had.1..).unwrap_or_default());
            .holds_beside(more + if had.0 == 0 { size_of::<Way>() } else { 0 });
            // (once stepping has run long, the calls inside what is eliminated are passed over, if the elimination fires)
            by_name: Default::default(),
            calls: Vec::new(),
            end: None,
            if let Some(on) = on.filter(|it| !it.stuck()) {
            if self.steps() - began > long {
            if v.tag() == Tag::Call {
            if way.end.is_some() || came_to != holder {
            kept: 1,
            let (frame, outside, _) = way.over[at];
            let came_to = way.calls.last().map(|it| DefId(self.m.aux(it.0)));
            let fires = long > LONG && v.waits() && self.m.kind(v) == Kind::Elim;
            let holder = tc.called(v).and_then(|d| tc.holder(d));
            let mut next = v;
            let next = self.m.step(call);
            let on = fires.then(|| self.m.force(self.m.part(v, 0)));
            loop {
            over: vec![(Val::NONE, 0, 0)],
            return v;
            return way.clone();
            self.m.tick();
            self.m.tick();
            self.past_the_last_call(&mut way);
            v = self.m.open(v);
            v = self.m.open(v);
            v = self.m.step(v);
            way.end = self.down(&mut way, (v, v), 0);
            way.end = self.down(way, (next, call), at);
            }
            }
            }
            }
            }
            } else if at == 0 {
            } else if v.waits() && self.is_a_frame(v) {
            } else if v.waits() {
            } else {
        (tc.m.aux(call), tc.m.parts(call).len() - 1 + self.over[at].2)
        // (taken out while it grows: if the work is broken off, nothing is left that is half made)
        by_steps.unwrap_or_else(|| self.m.force(v))
        if !v.waits() {
        if let Some((way, _)) = known.filter(|it| it.0.end.is_some() || it.0.calls.len() >= calls) {
        if way.calls.is_empty() {
        let (began, mut long) = (self.steps(), LONG);
        let (call, at) = self.calls[k];
        let (mut call, mut at) = *way.calls.last().expect("a call");
        let (mut v, mut at) = (v, over);
        let (mut v, mut at) = way.calls[k];
        let by_steps = self.within(LONG, |tc| {
        let had = (way.calls.len(), way.over.len());
        let holder = self.holder(DefId(self.m.aux(call)));
        let known = self.matcher.ways.ways.get(&v).filter(|it| it.1 == now);
        let known = self.matcher.ways.ways.remove(&v).filter(|it| it.1 == now);
        let more = size_of_val(&way.calls[had.0..])
        let mut v = self.m.open(v);
        let mut way = known.map_or_else(Way::new, |it| Rc::unwrap_or_clone(it.0));
        let now = self.moves_in(v);
        let way = Rc::new(way);
        loop {
        loop {
        self.m
        self.matcher.ways.ways.insert(v, (way.clone(), now));
        v
        v
        way
        Way {
        while at != 0 {
        while v.waits() && self.head_of(v).tag() != Tag::Call {
        while way.end.is_none() && way.calls.len() < calls {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        });
    /// `None`. Else gives the head form of the whole. `of` is a value equal to `v` from which the machine may compute afresh if stepping runs long.
    /// Call number `k` with the frames that wait for it put back.
    /// Computes until the value is a head form or has a folded call at its head.
    /// Extends the way from `v`, which stands under the frame `over` and those outside it. At a call: pushes it, sets `kept` to the length of `over`, and gives
    /// Follows the way to its next call, which is not the holder of the last, or to its end.
    /// One unfolding of a folded call, then [`Tc::fold`]. A sealed constant and the definition that holds its body count as one call.
    /// Steps are paid once for each value. A sealed constant's holder is left out.
    /// The definition of call `k`, and its number of frames, arguments included.
    /// The way from `v`, followed until it has `calls` calls or its end; with 0, as far as it is known, and at least to the first call.
    /// the ways from values, as far as they have been followed, each with [`Tc::moves_in`] at its making
    fn new() -> Way {
    fn past_the_last_call(&mut self, way: &mut Way) {
    pub fn down(&mut self, way: &mut Way, (v, of): (Val, Val), over: usize) -> Option<Val> {
    pub fn fold(&mut self, v: Val) -> Val {
    pub fn unfolding(&mut self, v: Val) -> Val {
    pub fn way(&mut self, v: Val, calls: usize) -> Rc<Way> {
    pub fn whole_at(&mut self, way: &Way, k: usize) -> Val {
    pub(super) fn name(&self, tc: &Tc, k: usize) -> (u32, usize) {
    ways: Map<Val, (Rc<Way>, u32)>,
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The unfoldings of a value.
/// The steps after which a value is computed outright.
/// What this file keeps for a call.
const LONG: u64 = 2_000;
impl Tc<'_, '_> {
impl Way {
pub(super) struct Kept {
use antt_values::{DefId, Kind, Map, Tag, Val};
use crate::tc::{Tc, UNITS};
use std::rc::Rc;
use super::Way;
}
}
}
