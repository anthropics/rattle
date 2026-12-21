// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of items, which all doors share. An item's id here is its place in the table; `outer` is the wire's.

use crate::hash::Map;
use crate::raw::Apart;
use crate::term::{Level, SYM, Terms, Tm, ids};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicUsize};
use std::sync::{Mutex, OnceLock};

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
pub(crate) const MAX_ROWS: usize = 1 << 26;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Body {
    Defined(Tm),
    Axiom,
    /// the declared type is to be `Sub A φ u`
    Sealed,
    /// it may come later: [`Globals::given`]
    Late,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Given {
    Not,
    /// an axiom from now on
    Never,
    Body(Tm),
}

pub struct Def {
    pub levels: u32,
    pub ty: Tm,
    pub body: Body,
    /// the higher unfolds first; the high half, then the low
    pub rank: [u64; 2],
    /// of a late body
    pub gift: Option<Box<Gift>>,
    /// 0, or one more than the number of the native operation that is bound to it (native.rs)
    pub native: AtomicU8,
    /// of a sealed constant: [`Def::face`]
    pub face: AtomicU32,
    /// what shape.rs has found of the body; 0 until then
    pub shape: std::sync::atomic::AtomicU64,
}

#[derive(Default)]
pub struct Gift {
    /// 0, 1 for never, or the term
    pub body: AtomicU32,
    /// `Globals::epoch` as it stood when that was given
    pub at: AtomicU32,
    /// the items that the term mentions
    pub mentions: OnceLock<Mentions>,
    /// it is of kind 5, and its type was checked
    pub checked: bool,
    /// of a type `A` or `[φ] → … → A`: A was found to be a type where nothing is assumed, under these limits, at this cost and
    /// with these reads
    pub stated: Option<([u64; 2], (u64, u64), crate::reads::Noted)>,
}

pub struct Symbol {
    pub bound: Tm,
    pub rank: [u64; 2],
    pub derived: OnceLock<Box<crate::held::SymbolInfo>>,
}

pub type Tele = Box<[Tm]>;

pub struct Record {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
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
    /// [face, term], under the parameters, all fields and the dimensions
    pub boundary: Box<[[Tm; 2]]>,
}

pub struct Sort {
    pub indices: Tele,
}

pub struct Data {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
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

pub enum Decl {
    Def(Def),
    Symbol(Symbol),
    Record(Box<Record>),
    Data(Box<Data>),
}

/// How many the type has, then those, then the others, each in order; nothing at all if there are none. Of a
/// definition they leave out the definitions, which can be read off its terms, unless the count has the mark `WHOLE`.
pub struct Mentions(Box<[u32]>);

impl Mentions {
    const WHOLE: u32 = 1 << 31;

    pub fn new(own: &[u32], all: &[u32], whole: bool) -> Mentions {
        let more = all.iter().filter(|it| own.binary_search(it).is_err());
        let count = (whole || own.len() + all.len() > 0).then_some(own.len() as u32);
        let count = count.map(|n| n | (u32::from(whole) * Self::WHOLE));
        Mentions(count.iter().chain(own).chain(more).copied().collect())
    }

    fn parts(&self) -> (&[u32], &[u32]) {
        (self.0.split_first()).map_or((&[], &[]), |(&n, rest)| {
            rest.split_at((n % Self::WHOLE) as usize)
        })
    }

    pub fn whole(&self) -> bool {
        self.0.first().is_some_and(|&n| n >= Self::WHOLE)
    }

    pub fn own(&self) -> &[u32] {
        self.parts().0
    }

    pub fn more(&self) -> &[u32] {
        self.parts().1
    }
}

const _: () = assert!(size_of::<OnceLock<Item>>() <= 88);

pub struct Item {
    /// its id on the wire
    pub outer: AtomicU32,
    /// the items that its type (of a declaration: any of its terms) and its body mention
    pub mentions: Mentions,
    /// of all its terms
    pub flags: u8,
    pub decl: Decl,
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

/// A table that grows by parts, so that no row moves: each twice the one before, up to 2¹⁴ rows.
struct Rows<T> {
    parts: Box<[Part<OnceLock<T>>]>,
    next: Apart<AtomicU32>,
}

impl<T> Rows<T> {
    fn new(most: usize) -> Self {
