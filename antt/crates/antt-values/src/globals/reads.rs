













































                    each(table << 2 | k, outer);
                    marks.bring(bound, word, 0);
                    marks.bring(bound, word, new);
                0 => (0, bit(Type) | bit(Body) | bit(Native), bit(Text)),
                3 => (0, 0, 0),
                _ => None,
                continue;
                Decl::Def(def) if def.body == Body::Sealed => Some(def.face),
                each(0, g.outer(ItemId(id)).1);
                for &word in g.terms.list(it.mentions[0]) {
                for &word in g.terms.list(it.mentions[1]).iter().chain(given) {
                if told >> k & 1 == 1 && outer != u32::MAX {
                let at = self.row(row[0] - 1);
                let given = given.map_or(&[][..], |it| g.terms.list(it.1));
                let given = it.owed.then(|| g.def(DefId(id)).given()).flatten();
                self.grow();
                self.rows[at] = row;
                table => (table, bit(Interface) | bit(Native), 0),
                }
                }
                }
            .filter_map(|&(id, _)| match &self.g.loaded(id)?.decl {
            .iter()
            // (a built-in definition may not have been named)
            // (a limit may have been met while it was loaded)
            0 => {}
            at = (at + 1) & last;
            for k in 0..4 {
            if 2 * self.taken > self.rows.len() {
            if g.loaded(id).is_none() {
            if new & first != 0 {
            if new & second != 0 {
            if row[0] != 0 {
            let (it, outer) = g.brief(id);
            let (table, first, second) = match it.kind {
            let body = table == 0 && new & bit(Native) != 0;
            let new = new | marks.mark(id, bit(Interface) | (u32::from(body) * bit(Body)));
            let told = new | (u32::from(new & bit(Bound) != 0) * bit(Body));
            new => self.fresh.push((item, new)),
            self.note(id, bits);
            self.opened(d);
            self.reads.note(Read::Rank, p.0);
            self.rows.clear();
            self.rows.resize(256, [0; 2]);
            self.rows.shrink_to(1 << 12);
            self.taken += 1;
            self.taken = 0;
            }
            }
            }
            }
            }
            }
            })
            };
        &self.0.get_mut().fresh
        (all.into_iter().filter_map(|x| self.g.sort_of(x))).any(|d| d == self.g.con(c).data)
        (rows.filter(|row| row[1] & bit(Read::Body) != 0)).map(|row| row[0] - 1)
        (self.g).elim_node(&mut self.terms.build(&mut self.pen), d, sort, ls)
        (self.g.con(c).data, self.g.con(c).at)
        (self.g.type_of_def(d)).unwrap_or_else(|| self.def(d).reference_type(self.terms))
        all.iter().for_each(|&(item, bits)| marks.note(item, bits));
        all.iter().for_each(|p| self.reads.note(Read::Bound, p.0));
        all.iter().for_each(|p| self.reads.note(Read::Bound, p.0));
        at
        bits & !read
        for p in all.iter().filter(|_| all.len() > 1) {
        for row in std::mem::replace(&mut self.rows, wider) {
        g.assume_all(&mut self.out(), all)
        if bits != 0 {
        if is {
        if self.taken > 0 {
        if was == 0 {
        is
        it
        let (rows, taken, fresh) = (vec![[0; 2]; 256], 0, Vec::new());
        let [was, read] = self.rows[at];
        let all = [Extension::Nat, Extension::Char, Extension::String];
        let at = self.row(id);
        let bits = counted | (u32::from(met) * bit(Native));
        let bound = g.bound.each_ref().map(|d| d.get().map(|d| d.0));
        let counted = u32::from(word >= ELIMINATED) * bit(Interface);
        let g = self.g;
        let id = word & !ELIMINATED;
        let is = self.def(d).body == Body::Axiom;
        let it = self.g.con(c);
        let last = self.rows.len() - 1;
        let marks = self.0.get_mut();
        let marks = self.0.get_mut();
        let met = (word != id || more & bit(Native) != 0) && bound.contains(&Some(id));
        let mut at = (id.wrapping_mul(0x9E37_79B9) >> (last as u32).leading_zeros()) as usize;
        let rows = self.0.get_mut().rows.iter();
        let wider = vec![[0; 2]; 4 * self.rows.len()];
        Marks { rows, taken, fresh }
        match self.mark(item, bits) {
        reads
        self.0.borrow_mut().note(item, bit(kind));
        self.0.get_mut().reset();
        self.data(d);
        self.def(d).body == Body::Sealed
        self.def(d).face
        self.def(d).levels
        self.def(d).rank
        self.def(d).ty
        self.fresh.clear();
        self.fresh.shrink_to(1 << 12);
        self.g.data(d)
        self.g.entails(p, q)
        self.g.greatest(held)
        self.g.greatest_of(all)
        self.g.loaded(d.0).is_some()
        self.g.record(r)
        self.g.reference(&mut self.terms.build(&mut self.pen), node)
        self.g.sort_of(x)
        self.g.sym(item)
        self.ranks_are_read(&all);
        self.reads.note(Read::Body, d.0);
        self.reads.note(Read::Bound, p.0);
        self.reads.note(Read::Bound, p.0);
        self.reads.note(Read::Interface, d.0);
        self.reads.note(Read::Interface, d.0);
        self.reads.note(Read::Interface, d.0);
        self.reads.note(Read::Interface, d.0);
        self.reads.note(Read::Interface, d.0);
        self.reads.note(Read::Interface, it.data.0);
        self.reads.note(Read::Interface, item);
        self.reads.note(Read::Interface, r.0);
        self.reads.note(Read::Rank, d.0);
        self.reads.note(Read::Type, d.0);
        self.reads.note(Read::Type, d.0);
        self.rows[at] = [id + 1, read | bits];
        Some(self.g.data(self.g.sort_of(x)?).first_con)
        use Read::*;
        use Read::*;
        while let Some((id, new)) = marks.fresh.pop() {
        while self.rows[at][0] != id + 1 && self.rows[at][0] != 0 {
        }
        }
        }
        }
        }
        }
        }
        }
        }
    #[cold]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    /// a definition's type was looked at
    /// A set is written in the order of its symbols' ranks.
    /// a symbol was assumed; on the wire, its body was read
    /// A value that it heads may be read back as a literal.
    /// All on which the task rests since the last call, as on the wire: what was noted, the sorts of the literals in the
    /// an item's id plus one, and what was read of it; a power of two, at most half of them taken
    /// Gives the bits that are new.
    /// Its first constructor.
    /// Of a sealed constant: the symbols under which it opens.
    /// texts that were read, and the data types that these eliminate.
    /// The data type that the literals of an extension inhabit.
    /// The eliminator of a sort; its levels are the declaration's and the motive's.
    /// The faces of the sealed constants among what has been read.
    /// The flag that a value of this item takes.
    /// The higher unfolds first.
    /// The item's row, or the free row where it belongs.
    /// The items whose bodies the task has read.
    /// The least set of symbols that holds these.
    /// The node of a `Def`, `Data`, `Elim`, `Record` or `PathCon`.
    /// The same for whoever only writes it: its declaration and its place there.
    /// the text of a body was taken
    /// The text of a definition's type, closed under its levels; of a sealed constant, without the seal.
    /// unfolded, or found wanting; of a sealed constant: opened
    /// What a text mentions, with what the read of the text hands on.
    /// what has been noted and not handed on
    /// What has been noted, for `note_all`.
    /// Where a constructor is declared.
    /// With the seal, which names the holder of the body.
    /// Without those that another entails.
    1 << kind as u32
    Body,
    Bound,
    fn bring(&mut self, bound: [Option<u32>; 3], word: u32, more: u32) {
    fn default() -> Marks {
    fn grow(&mut self) {
    fn mark(&mut self, id: u32, bits: u32) -> u32 {
    fn note(&mut self, item: u32, bits: u32) {
    fn reset(&mut self) {
    fn row(&self, id: u32) -> usize {
    fresh: Vec<(u32, u32)>,
    Interface,
    Native,
    pub fn con_place(&self, c: ConId) -> (DataId, u32) {
    pub fn con_ref(&self, c: ConId) -> ConRef {
    pub fn data(&self, d: DataId) -> &'h Data {
    pub fn declared_type(&mut self, d: DefId) -> Tm {
    pub fn elim_node(&mut self, d: DataId, sort: u32, ls: Levels) -> Tm {
    pub fn face_of(&mut self, d: DefId) -> Held {
    pub fn greatest(&self, held: Held) -> impl Iterator<Item = SymId> + use<'h> {
    pub fn greatest_of(&self, all: &[SymId]) -> Vec<SymId> {
    pub fn held_of(&mut self, all: Vec<SymId>) -> Held {
    pub fn is_an_axiom(&mut self, d: DefId) -> bool {
    pub fn is_loaded(&self, d: DefId) -> bool {
    pub fn is_sealed(&mut self, d: DefId) -> bool {
    pub fn levels_of(&mut self, d: DefId) -> u32 {
    pub fn literal_sort(&self, x: Extension) -> Option<DataId> {
    pub fn may_be_a_literal(&self, c: ConId) -> bool {
    pub fn rank_of(&mut self, d: DefId) -> u128 {
    pub fn record(&self, r: RecId) -> &'h Record {
    pub fn reference(&mut self, node: Node) -> Tm {
    pub fn reset(&mut self) {
    pub fn type_text(&mut self, d: DefId) -> Tm {
    pub(crate) fn bodies(&mut self) -> impl Iterator<Item = u32> {
    pub(crate) fn faces_among(&self, reads: &[(u32, u32)]) -> impl Iterator<Item = Held> {
    pub(crate) fn first_con(&self, x: Extension) -> Option<ConId> {
    pub(crate) fn is_assumed(&self, p: SymId) {
    pub(crate) fn note_all(&mut self, all: &[(u32, u32)]) {
    pub(crate) fn noted(&mut self) -> &[(u32, u32)] {
    pub(crate) fn sym(&self, item: u32) -> u8 {
    pub(crate) fn symbol_entails(&self, p: SymId, q: SymId) -> bool {
    pub(super) fn note(&self, kind: Read, item: u32) {
    pub(super) fn opened(&self, d: DefId) {
    pub(super) fn ranks_are_read(&self, all: &[SymId]) {
    pub(super) fn since(&mut self, g: &Globals, mut each: impl FnMut(u8, u32)) {
    Rank,
    rows: Vec<[u32; 2]>,
    taken: usize,
    Text,
    Type,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!     let _ = m.def(d);
//!     let _ = m.def_row(d);
//!     let _ = m.g;
//!     m.levels_of(d)
//!   (A literal in a text that is read, and an operation that answers, are noted.)
//!   body is there or not. To be told that there is none is a read of the body.
//! - `def_id`, `outer_id`, `con_place`, `greatest`, `is_loaded`: ids, and where they lie; no fact about an item.
//! - `DefRow::op`, `literal_sort`, `first_con`: bindings are fixed before what uses them is read, and what is kept goes when they move.
//! - `includes`, `symbol_holds`: a set that holds was made by `held_of`, which read the bounds below it.
//! - `reference`: the node is built, not looked into; whoever is given the term reads what it names.
//! - loading, and what is derived from a declaration: functions of the item's own text.
//! - that a definition has a body or is to get one (`is_an_axiom`, which notes the interface): a call stays folded whether a
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```compile_fail,E0616
//! ```compile_fail,E0624
//! ```compile_fail,E0624
//! below, through the rows of shape.rs and through need.rs, and each of them notes what it shows. Left unnoted are:
//! fn all(m: &antt_values::Machine<'_>) {
//! fn noted(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) -> u32 {
//! fn raw(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) {
//! fn row(m: &mut antt_values::Machine<'_>, d: antt_values::DefId) {
//! Reads: the facts about items on which a task rests, for the cache. Outside `globals` an item is seen through the getters
//! What shape.rs and kept.rs keep from task to task is noted again by each task that uses it.
//! }
//! }
//! }
//! }
/// By an eliminator, whose node has taken its counts of arguments from the declaration.
/// On a mention of a data declaration: by a literal, a constructor or an eliminator, whose type has constructors.
/// The first four have the numbers of the wire.
/// The reads of a task. They can be noted also where the machine is only borrowed.
const fn bit(kind: Read) -> u32 {
impl Default for Marks {
impl Marks {
impl Reads {
impl<'h> Machine<'h> {
pub const ELIMINATED: u32 = LITERAL | 1 << 30;
pub const LITERAL: u32 = 1 << 31;
pub enum Read {
pub struct Reads(RefCell<Marks>);
struct Marks {
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{Levels, Node, Tm};
use std::cell::RefCell;
use super::{Body, ConId, ConRef, Data, DataId, Decl, DefId, Extension, Globals, ItemId, RecId};
use super::{Record, SymId};
}
}
}
}
}
}
}
