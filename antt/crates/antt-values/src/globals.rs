




















































                _ => Tm(0),
                Decl::Data(_) => 1,
                Decl::Def(_) => 0,
                Decl::Def(it) => it.reference_type(&self.terms),
                Decl::Record(_) => 2,
                Decl::Symbol(_) => 3,
            (it, _) => (*it, it.outer),
            (it, item) if it.outer == u32::MAX => (*it, item.outer.load(Relaxed)),
            .0
            .checked_sub(1)
            .get(usize::from(table) << 9 | (outer >> 22).min(1 << 11) as usize);
            .load(Acquire)
            .map(ItemId)
            .standing
            .try_update(Relaxed, Relaxed, more)
            .unwrap_or_else(|_| crate::limit::limit(crate::limit::Limit::Ids))
            .unwrap_or_else(|| panic!("item {id} has not been loaded"))
            _ => SYM,
            bindings: Apart::default(),
            bound: Default::default(),
            cons: Rows::new(),
            flags: item.flags,
            items: Rows::new(),
            kind: match item.decl {
            lasted: Mutex::new((0, Rows::new().into())),
            mentions: item.mentions,
            named: Rows::new(),
            natives: Apart::default(),
            next: Apart::default(),
            next_symbol: Apart::default(),
            Node::Def(d, _) if (d.0 as usize) < crate::text::BUILT_IN.len() => 0,
            None => (0, *self.named.get(id.0)),
            outer: item.outer.load(Relaxed),
            owed: matches!(&item.decl, Decl::Def(it) if !matches!(it.body, Body::Defined(_) | Body::Sealed)),
            parts: (0..1 << 9).map(|_| OnceLock::new()).collect(),
            rules: OnceLock::new(),
            self.cons.put(first + at, ConRef { data, at, fields });
            self.stand(self.new_named(outer));
            self.standing(0, outer).expect("it stands")
            Some((it, _)) => (it.kind % 3, it.outer),
            Some((it, item)) if it.outer == u32::MAX => (0, item.outer.load(Relaxed)),
            standing: (0..3 << 9).map(|_| OnceLock::new()).collect(),
            terms: Terms::new(words),
            ty: match &item.decl {
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            withdrawn: AtomicUsize::new(0),
            },
            },
        &self.items.get(id).1
        (both != 0).then_some((Tm((both >> 32) as u32), List(both as u32)))
        *self.cons.get(c.0)
        // (two threads may load one item: they are alike)
        _ = (self.def(d).gift).compare_exchange(0, both, Release, Relaxed);
        _ = open(open(&self.parts[(id >> 22) as usize], id >> 11), id).set(it);
        b.mk_flagged(node, sym)
        ConId(first)
        DefId(self.standing(0, outer).unwrap_or_else(new).0)
        doms: Tele,
        for (at, fields) in (0..).zip(fields) {
        Globals {
        id
        indices: Tele,
        it
        it
        it
        it
        ItemId(self.items.ids(1, 1 << 30))
        let (table, outer) = self.outer(id);
        let both = self.gift.load(Acquire);
        let both = u64::from(body.0) << 32 | u64::from(mentions.0);
        let brief = Brief {
        let data = self.data(d);
        let Decl::Data(it) = &self.item(d.0).decl else {
        let Decl::Def(it) = &self.item(d.0).decl else {
        let Decl::Record(it) = &self.item(r.0).decl else {
        let Decl::Symbol(it) = &self.item(p.0).decl else {
        let first = self.cons.ids(fields.len(), MAX_CONS);
        let id = self.new_id();
        let indices = data.sorts[sort as usize].indices.len();
        let more = |next: u32| (next as usize + count <= most).then(|| next + count as u32);
        let new = || {
        let part = self.parts[(id >> 22) as usize].get()?[(id >> 11) as usize % 2048].get()?;
        let part = top.filter(|_| outer < 1 << 31)?.get()?[(outer >> 11) as usize % 2048].get()?;
        let row = open(open(top, outer >> 11), outer);
        let shared = data.params.len() + data.sorts.len() + data.cons.len();
        let sym = match node {
        let top = &self.standing[usize::from(table) << 9 | (outer >> 22) as usize];
        let top = self
        match self.items.find(id.0) {
        match self.items.get(id) {
        names: Box<[Name]>,
        part[id as usize % 2048].get()
        part[outer as usize % 2048]
        row.compare_exchange(0, id.0 + 1, Release, Relaxed).is_ok()
        Rows {
        self.bound[x as usize].get().copied()
        self.derived.get().expect("an installed declaration")
        self.find(id)
        self.items.find(d.0).map(|it| it.0.ty)
        self.items.find(id).map(|it| &*it.1)
        self.items.get(id).0.flags & SYM
        self.items.put(id.0, (brief, Box::new(item)));
        self.named.put(id.0, outer);
        self.next
        self.reference(b, Node::Elim(d, sort, ls, shared as u32, indices as u32))
        sort: u32,
        }
        }
        }
        }
        }
        };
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
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    &part.get_or_init(|| (0..2048).map(|_| T::default()).collect())[at as usize % 2048]
    /// 0, or one more than the number of the native operation that is bound to it (native.rs)
    /// [face, term], under the parameters, all fields and the dimensions
    /// `u32::MAX` of a built-in definition, which is named later
    /// a late body, with the items that it mentions
    /// A late body; another thread may have given it.
    /// an axiom from now on
    /// An id that stands for nothing but this one of the wire.
    /// Below 2²⁴.
    /// constructor k is `ConId(first_con.0 + k)`
    /// From now on the item stands, unless another has its id on the wire.
    /// how many late bodies have been taken back
    /// Ids for the constructors of `data`, which have these numbers of fields; the first is returned.
    /// it came without a body
    /// it is there, and is loaded when it is opened: from the item's part, or else as one that came late
    /// it may come later
    /// its id on the wire
    /// its place in the declaration
    /// its table on the wire, or 3 of a symbol
    /// its type, under the parameters and the earlier external fields
    /// None: a definition that has been named and not loaded.
    /// of a definition that was named before it was loaded: its id on the wire
    /// of a definition: the type of a reference to it
    /// of a sealed constant: the symbols under which it opens
    /// of all its terms
    /// of the fields, then of the dimensions
    /// of the parameters
    /// of the parameters
    /// the declared type is to be `Sub A φ u`
    /// The first of so many new ids, all below `most`.
    /// The flag that a value of this item takes.
    /// the higher unfolds first
    /// The id of a definition, which need not have been loaded.
    /// the items that its type (of a declaration: any of its terms) and its body mention
    /// the items that stand, each as its id plus one, by table and id on the wire, in a tree of three levels
    /// The node of a `Def`, `Data`, `Elim`, `Record` or `PathCon`. (That of a definition may be made before it is loaded.)
    /// the operations that are bound, by the id on the wire; how many bindings have been taken in
    /// the sort of each extension, once it is bound
    /// The table and the id that the item has on the wire.
    /// The type of a reference to a definition, if that is loaded.
    /// under the parameters and the earlier fields
    /// under the parameters and the external fields
    /// under those, and the earlier domains
    /// With room for so many words of terms.
    /// With the id on the wire.
    /// with the number of bindings under which it holds
    Axiom,
    bindings: Apart<Mutex<usize>>,
    Body(Tm),
    body: Body,
    bound: [OnceLock<DataId>; 3],
    Char,
    ConId
    cons: Rows<ConRef>,
    Data(Box<Data>),
    DataId,
    decl: Decl,
    Def(Def),
    DefId,
    Defined(Tm),
    Ext(Tm),
    face: crate::held::Held,
    flags: u8,
    flags: u8,
    fn brief(&self, id: u32) -> (Brief, u32) {
    fn con(&self, c: ConId) -> ConRef {
    fn data(&self, d: DataId) -> &Data {
    fn def(&self, d: DefId) -> &Def {
    fn elim_node(&self, b: &mut Builder, d: DataId, sort: u32, ls: Levels) -> Tm {
    fn get(&self, id: u32) -> &T {
    fn give(&self, d: DefId, body: Tm, mentions: List) {
    fn given(&self) -> Option<(Tm, List)> {
    fn ids(&self, count: usize, most: usize) -> u32 {
    fn item(&self, id: u32) -> &Item {
    fn loaded(&self, id: u32) -> Option<&Item> {
    fn name_def(&self, outer: u32) -> DefId {
    fn new_cons(&self, data: DataId, fields: impl ExactSizeIterator<Item = u32>) -> ConId {
    fn new_id(&self) -> ItemId {
    fn new_named(&self, outer: u32) -> ItemId {
    fn outer(&self, id: ItemId) -> (u8, u32) {
    fn put(&self, id: ItemId, item: Item) {
    fn record(&self, r: RecId) -> &Record {
    fn reference(&self, b: &mut Builder, node: Node) -> Tm {
    fn sort_of(&self, x: Extension) -> Option<DataId> {
    fn stand(&self, id: ItemId) -> bool {
    fn standing(&self, table: u8, outer: u32) -> Option<ItemId> {
    fn sym(&self, id: u32) -> u8 {
    fn symbol(&self, p: SymId) -> &held::SymbolInfo {
    fn type_of_def(&self, d: DefId) -> Option<Tm> {
    gift: AtomicU64,
    ItemId,
    items: Rows<(Brief, Box<Item>)>,
    kind: u8,
    lasted: Mutex<(usize, crate::kept::Lasted)>,
    Late,
    levels: u32,
    mentions: [List; 2],
    mentions: [List; 2],
    named: Rows<u32>,
    Nat,
    native: AtomicU8,
    natives: Apart<RwLock<Map<u32, u8>>>,
    Never,
    next: Apart<AtomicU32>,
    next_symbol: Apart<AtomicU32>,
    Not,
    outer: AtomicU32,
    outer: u32,
    owed: bool,
    parts: Box<[Part<Part<OnceLock<T>>>]>,
    pub at: u32,
    pub boundary: Box<[[Tm; 2]]>,
    pub cons: Box<[Con]>,
    pub data: DataId,
    pub derived: OnceLock<crate::data::DataInfo>,
    pub derived: OnceLock<crate::data::RecordInfo>,
    pub dims: u32,
    pub fields: Box<[Field]>,
    pub fields: Tele,
    pub fields: u32,
    pub first_con: ConId,
    pub fn info(&self) -> &crate::data::DataInfo {
    pub indices: Tele,
    pub indices: Tele,
    pub labels: crate::term::Labels,
    pub levels: u32,
    pub levels: u32,
    pub names: Box<[Name]>,
    pub names: Box<[Name]>,
    pub names: Box<[Name]>,
    pub names: Box<[Name]>,
    pub params: Tele,
    pub params: Tele,
    pub sort: u32,
    pub sorts: Box<[Sort]>,
    pub terms: Terms,
    pub universe: Level,
    pub universe: Level,
    pub(crate) fn find(&self, id: u32) -> Option<&T> {
    pub(crate) fn new() -> Self {
    pub(crate) fn new(words: usize) -> Globals {
    pub(crate) fn put(&self, id: u32, it: T) {
    pub(crate) rules: OnceLock<crate::kan::Rules>,
    rank: u128,
    Rec {
    RecId,
    Record(Box<Record>),
    Sealed,
    standing: Box<[Part<Part<AtomicU32>>]>,
    String,
    Symbol(Box<held::SymbolInfo>),
    SymId,
    ty: Tm,
    ty: Tm,
    withdrawn: AtomicUsize,
    Withheld(bool),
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
    },
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The table of items, which all threads share. An item's id here is its place in the table; `outer` is the wire's.
//! What an item is can be seen only here and in the modules below, which load items and hand them out: see [`reads`].
/// 2¹¹ rows, once one of them is written.
/// A table that grows by parts, so that no row moves: of 2¹¹ rows each, in lists of as many.
/// What is asked most of an item lies in its row.
const MAX_CONS: usize = 1 << 24;
enum Decl {
fn open<T: Default>(part: &Part<T>, at: u32) -> &T {
ids!(
impl Data {
impl Def {
impl Globals {
impl<T> Rows<T> {
mod round;
pub enum Body {
pub enum Extension {
pub enum Field {
pub enum Given {
pub mod data;
pub mod held;
pub mod need;
pub mod reads;
pub mod shape;
pub struct Con {
pub struct ConRef {
pub struct Data {
pub struct Globals {
pub struct Record {
pub struct Sort {
pub type Tele = Box<[Tm]>;
pub(crate) mod load;
pub(crate) mod text;
pub(crate) struct Rows<T> {
struct Brief {
struct Def {
struct Item {
type Part<T> = OnceLock<Box<[T]>>;
use crate::hash::Map;
use crate::raw::Apart;
use crate::term::{Builder, Level, Levels, List, Name, Node, SYM, Terms, Tm, ids};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Mutex, OnceLock, RwLock};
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
