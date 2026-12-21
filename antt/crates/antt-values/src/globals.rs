// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of items, which all threads share. An item's id here is its place in the table; `outer` is the wire's.
//! What an item is can be seen only here and in the modules below, which load items and hand them out: see [`reads`].

pub mod data;
pub mod held;
pub(crate) mod load;
pub mod need;
pub mod reads;
mod round;
pub mod shape;
pub(crate) mod text;

use crate::hash::Map;
use crate::raw::Apart;
use crate::term::{Builder, Level, Levels, List, Name, Node, SYM, Terms, Tm, ids};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Mutex, OnceLock, RwLock};

ids!(
    ItemId,
    DefId,
    DataId,
    RecId,
    SymId,
    /// Below 2²⁴.
    ConId
);

const MAX_CONS: usize = 1 << 24;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Body {
    Defined(Tm),
    Axiom,
    /// the declared type is to be `Sub A φ u`
    Sealed,
    /// it may come later
    Late,
    /// it is there, and is loaded when it is opened: from the item's part, or else as one that came late
    Withheld(bool),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Given {
    Not,
    /// an axiom from now on
    Never,
    Body(Tm),
}

struct Def {
    levels: u32,
    ty: Tm,
    body: Body,
    /// the higher unfolds first
    rank: u128,
    /// a late body, with the items that it mentions
    gift: AtomicU64,
    /// 0, or one more than the number of the native operation that is bound to it (native.rs)
    native: AtomicU8,
    /// of a sealed constant: the symbols under which it opens
    face: crate::held::Held,
}

impl Def {
    fn given(&self) -> Option<(Tm, List)> {
        let both = self.gift.load(Acquire);
        (both != 0).then_some((Tm((both >> 32) as u32), List(both as u32)))
    }
}

pub type Tele = Box<[Tm]>;

pub struct Record {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
    /// of the parameters
    pub names: Box<[Name]>,
    pub labels: crate::term::Labels,
    /// under the parameters and the earlier fields
    pub fields: Tele,
    pub derived: OnceLock<crate::data::RecordInfo>,
}

pub enum Field {
    /// its type, under the parameters and the earlier external fields
    Ext(Tm),
    /// under those, and the earlier domains
    Rec {
        doms: Tele,
        names: Box<[Name]>,
        sort: u32,
        indices: Tele,
    },
}

pub struct Con {
    pub fields: Box<[Field]>,
    pub sort: u32,
    /// under the parameters and the external fields
    pub indices: Tele,
    pub dims: u32,
    /// of the fields, then of the dimensions
    pub names: Box<[Name]>,
    /// [face, term], under the parameters, all fields and the dimensions
    pub boundary: Box<[[Tm; 2]]>,
}

pub struct Sort {
    pub indices: Tele,
    pub names: Box<[Name]>,
}

pub struct Data {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
    /// of the parameters
    pub names: Box<[Name]>,
    pub sorts: Box<[Sort]>,
    pub cons: Box<[Con]>,
    /// constructor k is `ConId(first_con.0 + k)`
    pub first_con: ConId,
    pub derived: OnceLock<crate::data::DataInfo>,
}

impl Data {
    pub fn info(&self) -> &crate::data::DataInfo {
        self.derived.get().expect("an installed declaration")
    }
}

enum Decl {
    Def(Def),
    Symbol(Box<held::SymbolInfo>),
    Record(Box<Record>),
    Data(Box<Data>),
}

struct Item {
    /// its id on the wire
    outer: AtomicU32,
    /// the items that its type (of a declaration: any of its terms) and its body mention
    mentions: [List; 2],
    /// of all its terms
    flags: u8,
    decl: Decl,
}

/// What is asked most of an item lies in its row.
#[derive(Clone, Copy)]
struct Brief {
    /// `u32::MAX` of a built-in definition, which is named later
    outer: u32,
    /// its table on the wire, or 3 of a symbol
    kind: u8,
    flags: u8,
    /// it came without a body
    owed: bool,
    mentions: [List; 2],
    /// of a definition: the type of a reference to it
    ty: Tm,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Extension {
    Nat,
    Char,
    String,
}

#[derive(Clone, Copy)]
pub struct ConRef {
    pub data: DataId,
    /// its place in the declaration
    pub at: u32,
    pub fields: u32,
}

/// A table that grows by parts, so that no row moves: of 2¹¹ rows each, in lists of as many.
pub(crate) struct Rows<T> {
    parts: Box<[Part<Part<OnceLock<T>>>]>,
    next: Apart<AtomicU32>,
}

impl<T> Rows<T> {
    pub(crate) fn new() -> Self {
        Rows {
            parts: (0..1 << 9).map(|_| OnceLock::new()).collect(),
            next: Apart::default(),
        }
    }

    /// The first of so many new ids, all below `most`.
    fn ids(&self, count: usize, most: usize) -> u32 {
        let more = |next: u32| (next as usize + count <= most).then(|| next + count as u32);
        self.next
            .0
            .try_update(Relaxed, Relaxed, more)
            .unwrap_or_else(|_| crate::limit::limit(crate::limit::Limit::Ids))
    }

    pub(crate) fn put(&self, id: u32, it: T) {
        // (two threads may load one item: they are alike)
        _ = open(open(&self.parts[(id >> 22) as usize], id >> 11), id).set(it);
    }

    #[inline]
    pub(crate) fn find(&self, id: u32) -> Option<&T> {
        let part = self.parts[(id >> 22) as usize].get()?[(id >> 11) as usize % 2048].get()?;
        part[id as usize % 2048].get()
    }

    #[inline]
    fn get(&self, id: u32) -> &T {
        self.find(id)
            .unwrap_or_else(|| panic!("item {id} has not been loaded"))
    }
