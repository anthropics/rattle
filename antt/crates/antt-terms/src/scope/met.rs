










                    crate::store::table::room_in_set(&mut self.passed);
                    crate::store::table::room_in_set(&mut self.passed_under);
                    self.passed.insert((word, t, root, depth, lax));
                    self.passed_under.insert((t, binder, lax));
                    self.passes += 2;
                crate::store::table::room_in_map(&mut self.far);
                Seen::Others(root, depth, word) => {
                Seen::Under(binder) => {
                self.far.entry(t).or_default()
                }
                }
            ..Met::default()
            crate::store::table::room_in_map(&mut self.named);
            first: block.end - len as u32,
            let named = !u64::MAX.checked_shl(bound).unwrap_or(0);
            let named = *self.named.entry(t).or_insert(reach.named);
            let passed = was.0 & (Mark::PASSED[0] | Mark::PASSED[usize::from(lax)]) != 0;
            mark.0 |= Mark::PASSED[usize::from(lax)];
            Mark::FAR => u32::MAX,
            match sc.seen(Reach { bound, named }) {
            near,
            None => {
            on: true,
            reach => reach,
            return 0;
            return None;
            return passed.then_some(Reach { bound, named });
            Seen::Others(root, depth, word) => self.passed.contains(&(word, t, root, depth, lax)),
            Seen::Under(binder) => self.passed_under.contains(&(t, binder, lax)),
            Some(mark) => mark,
            }
            }
        *self = Met {
        if !self.on {
        if !self.on {
        if bound <= sc.terms {
        if bound <= sc.terms {
        let all = self.passes + 1;
        let bound = mark.reach();
        let bound = was.reach();
        let len = block.len().min(1 << 22);
        let mark = self.mark_mut(t);
        let mark = self.mark_mut(t);
        let mut near = crate::store::table::vec_with_room(len);
        let named = *self.named.get(&t)?;
        let passed = match sc.seen(reach) {
        let reach = Reach { bound, named };
        let was = *mark;
        mark.0 = mark.0 & 15 | reach.bound.min(Mark::FAR) << 4;
        mark.0 |= Mark::MET | (was.0 & Mark::MET) << 1;
        match (self.near).get_mut(t.index().wrapping_sub(self.first) as usize) {
        match self.0 >> 4 {
        near.resize(len, Mark::default());
        passed.then_some(reach)
        self.binders
        self.binders = crate::store::table::next_id(self.binders as usize + 1);
        self.passes = all % 1024;
        u64::from(all / 1024) * (32 << 10)
        }
        }
        }
        }
        }
        }
        } else if mark.0 & Mark::TWICE != 0 {
        };
        };
    /// (The word comes first: the hash spreads what comes last too little.)
    /// [`Reach::named`] of those, as it was at the first such pass
    /// `t`, which was met so, has passed. The bytes to charge: 32 a pass, wherever the mark lies, and 64 more if it is listed by what it names, a thousand at a time.
    /// A number that no other binder of this task's walks has.
    /// Every free index is below this.
    /// From now on nodes are marked, and none is yet. Most are expected in `block`.
    /// It has passed over term variables alone, at a place for a term or in an argument; at a place for a type or a pretype.
    /// The marks of the nodes from `first` on, and those of the others.
    /// The nodes that have passed over variables of other classes too, each with what it saw of its context ([`Seen`]), and whether as a pretype.
    /// The walk meets `t` in `sc`, at a place for a term or in an argument, or with `lax` for a type or a pretype. Its reach, if it has passed where that shows that it passes here.
    binders: u32,
    const FAR: u32 = u32::MAX >> 4;
    const MET: u32 = 1;
    const PASSED: [u32; 2] = [4, 8];
    const TWICE: u32 = 2;
    far: HashMap<TmId, Mark, FixedState>,
    first: u32,
    fn mark_mut(&mut self, t: TmId) -> &mut Mark {
    fn reach(self) -> u32 {
    named: HashMap<TmId, u64, FixedState>,
    near: Vec<Mark>,
    on: bool,
    passed: HashSet<(u64, TmId, u32, u32, bool), FixedState>,
    passed_under: HashSet<(TmId, u32, bool), FixedState>,
    passes: u32,
    pub(crate) fn begin(&mut self, block: Block) {
    pub(super) fn binder(&mut self) -> u32 {
    pub(super) fn meet(&mut self, t: TmId, sc: &Scope<'_, '_>, lax: bool) -> Option<Reach> {
    pub(super) fn pass(&mut self, t: TmId, sc: &Scope<'_, '_>, lax: bool, reach: Reach) -> u64 {
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The marks that the walk keeps by node: a node that is met twice is walked once for each place.
/// What the walk knows of a node: four bits, and above them a bound on its free indices.
impl Mark {
impl Met {
pub(crate) struct Met {
struct Mark(u32);
use crate::store::FixedState;
use crate::syntax::Block;
use std::collections::{HashMap, HashSet};
use super::*;
}
}
}
