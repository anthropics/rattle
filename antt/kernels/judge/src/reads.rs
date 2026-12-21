// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an answer rests on, and where a body leads.

use crate::data::any_node;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::limit::{Res, want};
use crate::machine::Machine;
use crate::raw::prefetch;
use crate::term::{Node, Tm};
use std::cell::RefCell;
use std::sync::atomic::Ordering::{Relaxed, Release};

/// The first four have the numbers of the wire.
#[derive(Clone, Copy)]
pub enum Read {
    Interface,
    /// unfolded, or found wanting; of a sealed constant: opened
    Body,
    Native,
    Rank,
    /// a definition's type or a declaration was looked at
    Text,
    /// a symbol was assumed; on the wire, its body was read
    Bound,
    /// a definition was seen to be no seal, which its body's read says too
    Kind,
}

/// On a mention of a data declaration: by a literal, a constructor or an eliminator, whose type has constructors.
pub const LITERAL: u32 = 1 << 31;
/// Beside that, by an eliminator, whose node holds the declaration's counts.
pub const ELIMINATED: u32 = 1 << 30;
pub const MARKS: u32 = LITERAL | ELIMINATED;

const fn bit(kind: Read) -> u32 {
    1 << kind as u32
}

/// With the interface, if it was seen to be no seal and its body was not read.
fn told(read: u32) -> u32 {
    let kind = read & (bit(Read::Kind) | bit(Read::Body)) == bit(Read::Kind);
    read | (u32::from(kind) * bit(Read::Interface))
}

#[derive(Default)]
struct Marks {
    /// an item's id plus one, and what was read of it; a power of two, at most half of them taken
    rows: Vec<[u32; 2]>,
    items: Vec<u32>,
}

/// Items, each above the six bits of what was read of it.
pub type Noted = Box<[u32]>;
const _: () = assert!(MAX_ROWS <= 1 << 26);

/// Whoever looks at an item notes it, also where the machine is only borrowed.
#[derive(Default)]
pub struct Reads(RefCell<Marks>);

impl Marks {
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

    fn read(&self, id: u32) -> u32 {
        self.rows[self.row(id)][1]
    }

    /// Gives the bits that are new.
    #[inline]
    fn mark(&mut self, id: u32, bits: u32) -> u32 {
        let at = self.row(id);
        let [was, read] = self.rows[at];
        if was == 0 {
            self.items.push(id);
        }
        self.rows[at] = [id + 1, read | bits];
        if was == 0 && 2 * self.items.len() > self.rows.len() {
            let wider = vec![[0; 2]; 4 * self.rows.len()];
            for row in std::mem::replace(&mut self.rows, wider)
                .into_iter()
                .filter(|row| row[0] != 0)
            {
                let at = self.row(row[0] - 1);
                self.rows[at] = row;
            }
        }
        bits & !read
    }

    /// The lists of mentions that these new reads of an item bring, each with what it hands on.
    #[inline]
    fn brought<'g>(g: &'g Globals, id: u32, new: u32, to: &mut Vec<(&'g [u32], u32)>) {
        use Read::*;
        let mut bring = |named: &'g [u32], more| {
            if let Some(word) = named.last() {
                prefetch(word);
                to.push((named, more));
            }
        };
        if new & (bit(Text) | bit(Native)) != 0 {
            bring(g.item(id).mentions.own(), new & bit(Native));
        }
        if new & bit(Body) != 0 {
            g.body_mentions(id)
                .into_iter()
                .for_each(|named| bring(named, 0));
        }
    }
}

impl Reads {
    pub fn reset(&mut self) {
        let it = self.0.get_mut();
        if !it.items.is_empty() || it.rows.is_empty() {
            it.items.clear();
            it.items.shrink_to(1 << 12);
            it.rows.clear();
            it.rows.shrink_to(1 << 12);
            it.rows.resize(128, [0; 2]);
        }
    }

    pub fn new() -> Reads {
        let mut it = Reads::default();
        it.reset();
        it
    }

    pub fn add(&self, other: &Reads) {
        let (mut it, other) = (self.0.borrow_mut(), other.0.borrow());
        (other.items.iter()).for_each(|&id| _ = it.mark(id, other.read(id)));
    }

    /// What was noted, to be handed to [`Reads::again`].
    pub fn noted(&self) -> Noted {
        let it = self.0.borrow();
        (it.items.iter().map(|&id| id << 6 | told(it.read(id)) & 63)).collect()
    }

    /// The same, with the interfaces of these.
    pub fn noted_with(&self, named: &[u32]) -> Noted {
        (named.iter())
            .for_each(|&it| _ = self.0.borrow_mut().mark(it & !MARKS, bit(Read::Interface)));
        self.noted()
    }

    /// Adds what [`Reads::noted`] gave, and counts the interfaces of what is noted now in the same way.
    pub fn again(&self, noted: &[u32]) {
        let mut it = self.0.borrow_mut();
        (it.rows.iter_mut()).for_each(|row| row[1] = told(row[1]));
        (noted.iter()).for_each(|&word| _ = it.mark(word >> 6, word & 63));
    }

    #[inline]
    pub fn note(&self, kind: Read, item: u32) {
        self.0.borrow_mut().mark(item, bit(kind));
    }

    pub fn has(&self, kind: Read, item: u32) -> bool {
        self.0.borrow().read(item) & bit(kind) != 0
    }

    /// All on which the answer rests, as on the wire: what was noted, the interface of what the part's terms mention
    /// (`own`), and, in the texts that were read, the sorts of the literals and the declarations that are eliminated.
    pub fn all<'a>(&mut self, g: &'a Globals, own: &'a [u32], mut each: impl FnMut(u8, u32)) {
        use Read::*;
