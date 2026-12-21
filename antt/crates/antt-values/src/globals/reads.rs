// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads: the facts about items on which a task rests, for the cache. Outside `globals` an item is seen through the getters
//! below, through the rows of shape.rs and through need.rs, and each of them notes what it shows. Left unnoted are:
//! - `def_id`, `outer_id`, `con_place`, `greatest`, `is_loaded`: ids, and where they lie; no fact about an item.
//! - that a definition has a body or is to get one (`is_an_axiom`, which notes the interface): a call stays folded whether a
//!   body is there or not. To be told that there is none is a read of the body.
//! - `reference`: the node is built, not looked into; whoever is given the term reads what it names.
//! - `DefRow::op`, `literal_sort`, `first_con`: bindings are fixed before what uses them is read, and what is kept goes when they move.
//!   (A literal in a text that is read, and an operation that answers, are noted.)
//! - `includes`, `symbol_holds`: a set that holds was made by `held_of`, which read the bounds below it.
//! - loading, and what is derived from a declaration: functions of the item's own text.
//!
//! What shape.rs and kept.rs keep from task to task is noted again by each task that uses it.
//!
//! ```
//! fn noted(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) -> u32 {
//!     m.levels_of(d)
//! }
//! ```
//! ```compile_fail,E0624
//! fn raw(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) {
//!     let _ = m.def(d);
//! }
//! ```
//! ```compile_fail,E0624
//! fn row(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) {
//!     let _ = m.def_row(d);
//! }
//! ```
//! ```compile_fail,E0616
//! fn all(m: &antt_values::Machine<'_>) {
//!     let _ = m.g;
//! }
//! ```

use super::{Body, ConId, ConRef, Data, DataId, Decl, DefId, Extension, Globals, ItemId, RecId};
use super::{Record, SymId};
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{Levels, Node, Tm};
use std::cell::RefCell;

/// The first four have the numbers of the wire.
#[derive(Clone, Copy)]
pub enum Read {
    Interface,
    /// unfolded, or found wanting; of a sealed constant: opened
    Body,
    Native,
    Rank,
    /// a definition's type was looked at
    Type,
    /// a symbol was assumed; on the wire, its body was read
    Bound,
    /// the text of a body was taken
    Text,
}

/// On a mention of a data declaration: by a literal, a constructor or an eliminator, whose type has constructors.
pub const LITERAL: u32 = 1 << 31;
/// By an eliminator, whose node has taken its counts of arguments from the declaration.
pub const ELIMINATED: u32 = LITERAL | 1 << 30;

const fn bit(kind: Read) -> u32 {
    1 << kind as u32
}

struct Marks {
    /// an item's id plus one, and what was read of it; a power of two, at most half of them taken
    rows: Vec<[u32; 2]>,
    taken: usize,
    /// what has been noted and not handed on
    fresh: Vec<(u32, u32)>,
}

impl Default for Marks {
    fn default() -> Marks {
        let (rows, taken, fresh) = (vec![[0; 2]; 256], 0, Vec::new());
        Marks { rows, taken, fresh }
    }
}

impl Marks {
    fn reset(&mut self) {
        self.fresh.clear();
        self.fresh.shrink_to(1 << 12);
        if self.taken > 0 {
            self.rows.clear();
            self.rows.shrink_to(1 << 12);
            self.rows.resize(256, [0; 2]);
            self.taken = 0;
        }
    }

    /// The item's row, or the free row where it belongs.
    #[inline]
    fn row(&self, id: u32) -> usize {
        let last = self.rows.len() - 1;
        let mut at = (id.wrapping_mul(0x9E37_79B9) >> (last as u32).leading_zeros()) as usize;
        while self.rows[at][0] != id + 1 && self.rows[at][0] != 0 {
            at = (at + 1) & last;
        }
        at
    }

    /// Gives the bits that are new.
    #[inline]
    fn mark(&mut self, id: u32, bits: u32) -> u32 {
        let at = self.row(id);
        let [was, read] = self.rows[at];
        self.rows[at] = [id + 1, read | bits];
        if was == 0 {
            self.taken += 1;
            if 2 * self.taken > self.rows.len() {
                self.grow();
            }
        }
        bits & !read
    }

    #[cold]
    fn grow(&mut self) {
        let wider = vec![[0; 2]; 4 * self.rows.len()];
        for row in std::mem::replace(&mut self.rows, wider) {
            if row[0] != 0 {
                let at = self.row(row[0] - 1);
                self.rows[at] = row;
            }
        }
    }

    #[inline]
    fn note(&mut self, item: u32, bits: u32) {
        match self.mark(item, bits) {
            0 => {}
            new => self.fresh.push((item, new)),
        }
    }

    /// What a text mentions, with what the read of the text hands on.
    #[inline]
    fn bring(&mut self, bound: [Option<u32>; 3], word: u32, more: u32) {
        use Read::*;
        let id = word & !ELIMINATED;
        let met = (word != id || more & bit(Native) != 0) && bound.contains(&Some(id));
        let counted = u32::from(word >= ELIMINATED) * bit(Interface);
        let bits = counted | (u32::from(met) * bit(Native));
        if bits != 0 {
            self.note(id, bits);
        }
    }
}

/// The reads of a task. They can be noted also where the machine is only borrowed.
#[derive(Default)]
pub struct Reads(RefCell<Marks>);

impl Reads {
    pub fn reset(&mut self) {
        self.0.get_mut().reset();
    }

    #[inline]
    pub(super) fn note(&self, kind: Read, item: u32) {
        self.0.borrow_mut().note(item, bit(kind));
    }

    /// The items whose bodies the task has read.
    pub(crate) fn bodies(&mut self) -> impl Iterator<Item = u32> {
        let rows = self.0.get_mut().rows.iter();
        (rows.filter(|row| row[1] & bit(Read::Body) != 0)).map(|row| row[0] - 1)
    }

    /// What has been noted, for `note_all`.
    pub(crate) fn noted(&mut self) -> &[(u32, u32)] {
        &self.0.get_mut().fresh
    }

    pub(crate) fn note_all(&mut self, all: &[(u32, u32)]) {
        let marks = self.0.get_mut();
        all.iter().for_each(|&(item, bits)| marks.note(item, bits));
    }

    /// All on which the task rests since the last call, as on the wire: what was noted, the sorts of the literals in the
    /// texts that were read, and the data types that these eliminate.
    pub(super) fn since(&mut self, g: &Globals, mut each: impl FnMut(u8, u32)) {
        use Read::*;
        let marks = self.0.get_mut();
        let bound = g.bound.each_ref().map(|d| d.get().map(|d| d.0));
        while let Some((id, new)) = marks.fresh.pop() {
