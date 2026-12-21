// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The marks that the walk keeps by node: a node that is met twice is walked once for each place.

use super::*;
use crate::store::FixedState;
use crate::syntax::Block;
use std::collections::{HashMap, HashSet};

/// What the walk knows of a node: four bits, and above them a bound on its free indices.
#[derive(Clone, Copy, Default)]
struct Mark(u32);

impl Mark {
    const MET: u32 = 1;
    const TWICE: u32 = 2;
    /// It has passed over term variables alone, at a place for a term or in an argument; at a place for a type or a pretype.
    const PASSED: [u32; 2] = [4, 8];
    const FAR: u32 = u32::MAX >> 4;

    /// Every free index is below this.
    fn reach(self) -> u32 {
        match self.0 >> 4 {
            Mark::FAR => u32::MAX,
            reach => reach,
        }
    }
}

#[derive(Default)]
pub(crate) struct Met {
    on: bool,
    /// The marks of the nodes from `first` on, and those of the others.
    first: u32,
    near: Vec<Mark>,
    far: HashMap<TmId, Mark, FixedState>,
    /// The nodes that have passed over variables of other classes too, each with what it saw of its context ([`Seen`]), and whether as a pretype.
    /// (The word comes first: the hash spreads what comes last too little.)
    passed: HashSet<(u64, TmId, u32, u32, bool), FixedState>,
    passed_under: HashSet<(TmId, u32, bool), FixedState>,
    /// [`Reach::named`] of those, as it was at the first such pass
    named: HashMap<TmId, u64, FixedState>,
    binders: u32,
    passes: u32,
}

impl Met {
    /// From now on nodes are marked, and none is yet. Most are expected in `block`.
    pub(crate) fn begin(&mut self, block: Block) {
        let len = block.len().min(1 << 22);
        let mut near = crate::store::table::vec_with_room(len);
        near.resize(len, Mark::default());
        *self = Met {
            on: true,
            first: block.end - len as u32,
            near,
            ..Met::default()
        };
    }

    fn mark_mut(&mut self, t: TmId) -> &mut Mark {
        match (self.near).get_mut(t.index().wrapping_sub(self.first) as usize) {
            Some(mark) => mark,
            None => {
