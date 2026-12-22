





















































                .collect()
                .map(|_| OnceLock::new())
            &part.get_or_init(|| (0..2048).map(|_| T::default()).collect())[at as usize % 2048]
            (0..256usize << part.min(6))
            .0
            .and_then(|rows| rows[at].get())
            .checked_sub(1)
            .expect("a row")
            .get()
            .get(usize::from(table) << 9 | (outer >> 22) as usize);
            .load(Acquire)
            .map(ItemId)
            .standing
            .try_update(Relaxed, Relaxed, more)
            .unwrap_or_else(|_| crate::limit::limit(crate::limit::Limit::Ids))
            0 => Given::Not,
            1 => Given::Never,
            bindings: AtomicU32::new(1),
            bound: Default::default(),
            cons: Rows::new(MAX_CONS),
            Decl::Data(_) => 1,
            Decl::Def(_) | Decl::Symbol(_) => 0,
            Decl::Record(_) => 2,
            epoch: AtomicU32::new(0),
            gifts: Mutex::default(),
            items: Rows::new(MAX_ROWS),
            next: Apart::default(),
            next_symbol: Apart::default(),
            operations: AtomicU32::new(0),
            parts: (0..(most >> 14) + 6).map(|_| OnceLock::new()).collect(),
            rest.split_at((n % Self::WHOLE) as usize)
            rooms: AtomicUsize::new(0),
            rules: OnceLock::new(),
            self.cons.put(first + at, ConRef { data, at, fields });
            standing: (0..3 << 9).map(|_| OnceLock::new()).collect(),
            t => Given::Body(Tm(t)),
            terms: Terms::new(words),
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
        (bits as usize + (id >> bits) - 9, id % (1 << bits))
        (it.rank, item.outer.load(Relaxed))
        (self.0.split_first()).map_or((&[], &[]), |(&n, rest)| {
        (table, item.outer.load(Relaxed))
        *self.cons.get(c.0)
        assert!(rows[at].set(it).is_ok(), "one row an id");
        ConId(first)
        doms: Tele,
        fn open<T: Default>(part: &Part<T>, at: u32) -> &T {
        for (at, &(fields, _)) in (0..).zip(fields) {
        Globals {
        indices: Tele,
        it
        it
        it
        it
        ItemId(self.items.ids(1, MAX_ROWS))
        let (part, at) = Self::place(id);
        let (part, at) = Self::place(id);
        let (table, outer) = self.outer(id);
        let bits = id.ilog2().min(14);
        let count = (whole || own.len() + all.len() > 0).then_some(own.len() as u32);
        let count = count.map(|n| n | (u32::from(whole) * Self::WHOLE));
        let Decl::Data(it) = &self.item(d.0).decl else {
        let Decl::Def(it) = &item.decl else {
        let Decl::Def(it) = &self.item(d.0).decl else {
        let Decl::Record(it) = &self.item(r.0).decl else {
        let Decl::Symbol(it) = &self.item(p.0).decl else {
        let first = self.cons.ids(fields.len(), MAX_CONS);
        let id = id as usize + 256;
        let item = self.item(d.0);
        let item = self.item(id.0);
        let more = all.iter().filter(|it| own.binary_search(it).is_err());
        let more = |next: u32| (next as usize + count <= most).then(|| next + count as u32);
        let part = top.filter(|_| outer < 1 << 31)?.get()?[(outer >> 11) as usize % 2048].get()?;
        let row = open(open(top, outer >> 11), outer);
        let rows = self.parts[part].get_or_init(|| {
        let table = match item.decl {
        let top = &self.standing[usize::from(table) << 9 | (outer >> 22) as usize];
        let top = self
        match (self.def(d).gift.as_ref()).map_or(0, |it| it.body.load(Acquire)) {
        Mentions(count.iter().chain(own).chain(more).copied().collect())
        part[outer as usize % 2048]
        row.compare_exchange(0, id.0 + 1, Release, Relaxed).is_ok()
        Rows {
        self.0.first().is_some_and(|&n| n >= Self::WHOLE)
        self.bound[x as usize].get().copied()
        self.def(d).gift.as_ref().expect("a late body")
        self.derived.get().expect("an installed declaration")
        self.item(id).flags & SYM
        self.items.get(id)
        self.items.put(id.0, item);
        self.next
        self.parts().0
        self.parts().1
        self.parts[part]
        sort: u32,
        }
        }
        }
        }
        }
        })
        });
        };
        };
        };
        };
        };
        };
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    /// 0, 1 for never, or the term
    /// 0, or one more than the number of the native operation that is bound to it (native.rs)
    /// [face, term], under the parameters, all fields and the dimensions
    /// `Globals::epoch` as it stood when that was given
    /// an axiom from now on
    /// Below 2²⁴.
    /// bit k: the operation number k has its definition
    /// constructor k is `ConId(first_con.0 + k)`
    /// From now on the item stands, unless another has its id on the wire.
    /// held while a gift is looked at for a circle and given; the levels that gifts have lowered (reads.rs)
    /// Ids for the constructors of `data`, which have these numbers of fields (and dimensions or none); the first is returned.
    /// it is of kind 5, and its type was checked
    /// it may come later: [`Globals::given`]
    /// its id on the wire
    /// its place in the declaration
    /// Its rank, and the id that it has on the wire.
    /// its type, under the parameters and the earlier external fields
    /// moves at each binding
    /// moves at each gift and binding
    /// of a late body
    /// of a sealed constant: [`Def::face`]
    /// of a type `A` or `[φ] → … → A`: A was found to be a type where nothing is assumed, under these limits, at this cost and
    /// of all its terms
    /// the declared type is to be `Sub A φ u`
    /// The first of so many new ids, all below `most`.
    /// The flag that a reference to this item takes.
    /// the higher unfolds first; the high half, then the low
    /// the items that its type (of a declaration: any of its terms) and its body mention
    /// the items that stand, each as its id plus one, by table and id on the wire, in a tree of three levels
    /// the items that the term mentions
    /// the sort of each extension, once it is bound
    /// The table and the id that the item has on the wire.
    /// the words of all machines' heaps
    /// under the parameters and the earlier fields
    /// under the parameters and the external fields
    /// under those, and the earlier domains
    /// what shape.rs has found of the body; 0 until then
    /// With room for so many words of terms.
    /// with these reads
    Axiom,
    Body(Tm),
    Char,
    ConId
    cons: Rows<ConRef>,
    const WHOLE: u32 = 1 << 31;
    Data(Box<Data>),
    DataId,
    Def(Def),
    DefId,
    Defined(Tm),
    Ext(Tm),
    fn get(&self, id: u32) -> &T {
    fn ids(&self, count: usize, most: usize) -> u32 {
    fn new(most: usize) -> Self {
    fn parts(&self) -> (&[u32], &[u32]) {
    fn place(id: u32) -> (usize, usize) {
    fn put(&self, id: u32, it: T) {
    ItemId,
    items: Rows<Item>,
    Late,
    Nat,
    Never,
    next: Apart<AtomicU32>,
    Not,
    parts: Box<[Part<OnceLock<T>>]>,
    pub at: AtomicU32,
    pub at: u32,
    pub bindings: AtomicU32,
    pub body: AtomicU32,
    pub body: Body,
    pub bound: [OnceLock<DataId>; 3],
    pub bound: Tm,
    pub boundary: Box<[[Tm; 2]]>,
    pub checked: bool,
    pub cons: Box<[Con]>,
    pub data: DataId,
    pub decl: Decl,
    pub derived: OnceLock<Box<crate::held::SymbolInfo>>,
    pub derived: OnceLock<crate::data::DataInfo>,
    pub derived: OnceLock<crate::data::RecordInfo>,
    pub dims: u32,
    pub epoch: AtomicU32,
    pub face: AtomicU32,
    pub fields: Box<[Field]>,
    pub fields: Tele,
    pub fields: u32,
    pub first_con: ConId,
    pub flags: u8,
    pub fn con(&self, c: ConId) -> ConRef {
    pub fn data(&self, d: DataId) -> &Data {
    pub fn def(&self, d: DefId) -> &Def {
    pub fn gift(&self, d: DefId) -> &Gift {
    pub fn given(&self, d: DefId) -> Given {
    pub fn info(&self) -> &crate::data::DataInfo {
    pub fn item(&self, id: u32) -> &Item {
    pub fn more(&self) -> &[u32] {
    pub fn new(own: &[u32], all: &[u32], whole: bool) -> Mentions {
    pub fn new(words: usize) -> Globals {
    pub fn new_cons(&self, data: DataId, fields: &[(u32, bool)]) -> ConId {
    pub fn new_id(&self) -> ItemId {
    pub fn outer(&self, id: ItemId) -> (u8, u32) {
    pub fn own(&self) -> &[u32] {
    pub fn put(&self, id: ItemId, item: Item) {
    pub fn rank(&self, d: DefId) -> ([u64; 2], u32) {
    pub fn record(&self, r: RecId) -> &Record {
    pub fn sort_of(&self, x: Extension) -> Option<DataId> {
    pub fn stand(&self, id: ItemId) -> bool {
    pub fn standing(&self, table: u8, outer: u32) -> Option<ItemId> {
    pub fn sym(&self, id: u32) -> u8 {
    pub fn symbol(&self, p: SymId) -> &Symbol {
    pub fn whole(&self) -> bool {
    pub gift: Option<Box<Gift>>,
    pub gifts: Mutex<Map<u32, u32>>,
    pub indices: Tele,
    pub indices: Tele,
    pub labels: crate::term::Labels,
    pub levels: u32,
    pub levels: u32,
    pub levels: u32,
    pub mentions: Mentions,
    pub mentions: OnceLock<Mentions>,
    pub native: AtomicU8,
    pub next_symbol: Apart<AtomicU32>,
    pub operations: AtomicU32,
    pub outer: AtomicU32,
    pub params: Tele,
    pub params: Tele,
    pub rank: [u64; 2],
    pub rank: [u64; 2],
    pub rooms: AtomicUsize,
    pub rules: OnceLock<crate::kan::Rules>,
    pub shape: std::sync::atomic::AtomicU64,
    pub sort: u32,
    pub sorts: Box<[Sort]>,
    pub stated: Option<([u64; 2], (u64, u64), crate::reads::Noted)>,
    pub terms: Terms,
    pub ty: Tm,
    pub universe: Level,
    pub universe: Level,
    Rec {
    RecId,
    Record(Box<Record>),
    Sealed,
    standing: Box<[Part<Part<AtomicU32>>]>,
    String,
    Symbol(Symbol),
    SymId,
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
    },
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The table of items, which all doors share. An item's id here is its place in the table; `outer` is the wire's.
/// A table that grows by parts, so that no row moves: each twice the one before, up to 2¹⁴ rows.
/// definition they leave out the definitions, which can be read off its terms, unless the count has the mark `WHOLE`.
/// How many the type has, then those, then the others, each in order; nothing at all if there are none. Of a
/// Rows that are made once one of them is written.
const _: () = assert!(size_of::<OnceLock<Item>>() <= 88);
const MAX_CONS: usize = 1 << 24;
ids!(
impl Data {
impl Globals {
impl Mentions {
impl<T> Rows<T> {
pub enum Body {
pub enum Decl {
pub enum Extension {
pub enum Field {
pub enum Given {
pub struct Con {
pub struct ConRef {
pub struct Data {
pub struct Def {
pub struct Gift {
pub struct Globals {
pub struct Item {
pub struct Mentions(Box<[u32]>);
pub struct Record {
pub struct Sort {
pub struct Symbol {
pub type Tele = Box<[Tm]>;
pub(crate) const MAX_ROWS: usize = 1 << 26;
struct Rows<T> {
type Part<T> = OnceLock<Box<[T]>>;
use crate::hash::Map;
use crate::raw::Apart;
use crate::term::{Level, SYM, Terms, Tm, ids};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicUsize};
use std::sync::{Mutex, OnceLock};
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
