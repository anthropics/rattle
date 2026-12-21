// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hashes of a session's items: content hashes, for `antt-export` and for reports, and a cache's, which cover the names of bound
//! variables too.
//!
//! The kernel makes no hash. It records what a check read as (item, kind of read)
//! (`antt_terms::trace`), and this module hashes an item from the kernel's public API when somebody
//! asks. A definition has two hashes, of its interface and of its body. A data or record
//! declaration has one. `docs/export-format.md` gives the bytes under each.
//!
//! **What hangs on this code.** No verdict of the kernel's. A run that uses the cache takes a kept
//! result again while every hash kept with it still matches, so a fault here can make such a run say
//! yes where a check would say no. A run with `--no-cache` asks for no kept result. In every run the
//! elaborator also takes two auxiliary definitions for one where digests made of these records say
//! that their types and bodies are the same trees. On threads it takes a body only if the type that came
//! with it has the promised type's hash. The kernel judges what is then submitted.
//!
//! The code is outside the kernel crate.
//! The kernel's tests need it, to hold the read recorder to what a cache does with its
//! reads, so they compile this file by its path, and antt-bytes' `hash.rs`. That is why it names the kernel as
//! `antt_terms`, SHA-256 as `super::hash`, and nothing else of this crate.

#![allow(
    clippy::disallowed_types,
    reason = "the encoder's table of nodes met is never walked, and this file cannot name this crate's `hashed::Map`"
)]

use super::hash::{Digest, Sha256};
use antt_terms::Globals;
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody, ItemRef};
use antt_terms::published::Items;
use antt_terms::published::Table as Rows;
use antt_terms::record::RecordDecl;
use antt_terms::store::FixedHasher;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use std::collections::{HashMap, HashSet};
use std::hash::BuildHasherDefault;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

/// The hashes of ONE session's items, each made when it is first asked for and kept.
/// Whoever owns the session owns its table, and asks through [`Digests::of`] or [`Digests::in_task`].
///
/// A hash is kept under its item's id. The kernel issues an id once, and an item never changes, so a
/// kept hash stays true for as long as the session lives. The table may be shared between threads.
/// The hashes of an entry of a task's layer are not kept: the entry goes with its task.
///
/// There are two kinds of table. [`Digests::default`] keeps CONTENT hashes, which leave the names of bound variables out
/// ([`hash_term`]): they are what `antt-export` lists and what a report shows. [`Digests::with_bound_names`] keeps hashes that cover those
/// names too: they are what a cache holds a kept result to.
#[derive(Debug, Default)]
pub struct Digests {
    /// whether its hashes cover the names of bound variables
    bound_names: bool,
    /// The name of the session's first definition, from the first question on. A share of the
    /// allocation is held here, so no other session's name can have its address.
    session: OnceLock<Arc<str>>,
    ifaces: Cells,
    bodies: Cells,
    datas: Cells,
    records: Cells,
    entailed: Mutex<HashMap<u32, Arc<Entailed>, BuildHasherDefault<FixedHasher>>>,
}

/// A proposition symbol with a long bound and all that it entails ([`DigestsOf::entailed`]).
#[derive(Debug)]
pub struct Entailed {
    /// the symbol first, then the others in the order of a walk from bound to bound, each once
    pub symbols: Box<[DefId]>,
    hash: HashWhenAsked,
}

/// From how many conjuncts on a bound is long.
const A_LONG_BOUND: usize = 64;

/// A hash that is made when it is first asked for, or ahead of that.
#[derive(Debug, Default)]
struct HashWhenAsked(OnceLock<Digest>);

impl HashWhenAsked {
    /// The hash, made by `make` if nobody has made it yet. No thread waits while another MAKES a hash: two that ask at
    /// once both make it, and the first to store it is believed. One can wait for the moment in which the other stores.
    fn or_made_by(&self, make: impl FnOnce() -> Digest) -> Digest {
        if self.0.get().is_none() {
            let _ = self.0.set(make());
        }
        *self.0.get().expect("the cell was set")
    }
}

/// One cell for each number below `2^31`, where the ids of the session's tables end and those of a task's layer
/// begin. The cells stand in blocks, and a block is made when one of its cells is
/// first asked for. It never moves after that, so a reader takes no lock. Block `k` holds `2^k` cells,
/// so the room made is at most twice the highest number asked for.
#[derive(Debug, Default)]
pub struct Cells([OnceLock<Box<[HashWhenAsked]>>; 32]);

impl Cells {
    /// What the cell of `id` holds.
    pub fn get(&self, id: u32) -> Option<Digest> {
        let (block, first) = Cells::block_of(id)?;
        let cells = self.0[block].get()?;
        cells[(id + 1 - first) as usize].0.get().copied()
    }

    /// The block that has the cell of `id`, and its size.
    fn block_of(id: u32) -> Option<(usize, u32)> {
        (id < 1 << 31).then(|| ((id + 1).ilog2() as usize, 1 << (id + 1).ilog2()))
    }

    /// What the cell of `id` holds, or else what `make` gives, which is then kept there. From `2^31` up there is no
    /// cell: `make` is called every time.
    pub fn at(&self, id: u32, make: impl FnOnce() -> Digest) -> Digest {
        let Some((block, first)) = Cells::block_of(id) else {
            return make();
        };
        let cells =
            self.0[block].get_or_init(|| (0..first).map(|_| HashWhenAsked::default()).collect());
        cells[(id + 1 - first) as usize].or_made_by(make)
    }
}

#[cfg(test)]
impl Digests {
    /// How many hashes have been made and kept.
    pub(crate) fn kept(&self) -> usize {
        let rows = [&self.ifaces, &self.bodies, &self.datas, &self.records];
        let blocks = rows.into_iter().flat_map(|row| row.0.iter());
        let cells = blocks
            .filter_map(OnceLock::get)
            .flat_map(|block| block.iter());
        cells.filter(|cell| cell.0.get().is_some()).count()
    }
}

impl Digests {
    /// A table for a cache. A kept result holds bound names that came out of the items that it read: in the terms that it
    /// stores, and in the words of a note or a goal. So it is held to those names as well, and a run over the cache
    /// gives the bytes that a check from scratch gives.
    pub fn with_bound_names() -> Digests {
        Digests {
            bound_names: true,
            ..Digests::default()
        }
    }

    /// For questions about what `g` has published.
    ///
    /// # Panics
    /// If this table has been asked about another session's items.
    pub fn of<'a>(&'a self, g: &'a Globals) -> DigestsOf<'a> {
        self.over(g.terms(), g.items())
    }

    /// For questions about what the task of `ev` can read: what its session has published, and the
    /// entries of the task's own layer, which are gone when the task ends.
    ///
    /// # Panics
    /// As [`Digests::of`].
    pub fn in_task<'a, 'g: 'a>(&'a self, ev: &antt_terms::eval::Ev<'g, '_>) -> DigestsOf<'a> {
        self.over(ev.terms(), ev.items())
    }

    fn over<'a>(&'a self, terms: &'a Terms, items: Items<'a>) -> DigestsOf<'a> {
        let first = items.def(DefId(0));
        let first = &first
            .expect("a session begins with the kernel's prelude")
            .name;
        assert!(
            Arc::ptr_eq(self.session.get_or_init(|| Arc::clone(first)), first),
            "a table of hashes was asked about a session other than its own: a bug in antt, please report it"
        );
        DigestsOf {
            terms,
            items,
            kept: self,
        }
    }
}

/// A session's installed items, as any thread can read them.
#[derive(Clone, Copy)]
pub struct Installed<'a> {
    pub(super) defs: Rows<'a, Def>,
    pub(super) datas: Rows<'a, DataDecl>,
    pub(super) records: Rows<'a, RecordDecl>,
    pub(super) natives: &'a antt_terms::native::NativeBindings,
}

impl<'a> Installed<'a> {
    pub fn of(g: &'a Globals) -> Installed<'a> {
        Installed {
            defs: g.defs(),
            datas: g.datas(),
            records: g.records(),
            natives: g.native_bindings(),
        }
    }
    pub fn def(&self, d: DefId) -> Option<&'a Def> {
        self.defs.get(d.0 as usize)
    }
    pub fn data(&self, x: DataId) -> Option<&'a DataDecl> {
        self.datas.get(x.0 as usize)
    }
    pub fn record(&self, r: RecordId) -> Option<&'a RecordDecl> {
        self.records.get(r.0 as usize)
    }
}

/// A session as several threads can read it, with the table that keeps its hashes ([`Digests::ahead`]).
pub struct Ahead<'a> {
    shared: &'a Arc<antt_terms::syntax::SharedTerms>,
    items: Installed<'a>,
    kept: &'a Digests,
}

impl Digests {
    /// Publishes what `g` has closed, so that other threads can read it. Call it outside any call of the kernel's.
    ///
    /// # Panics
    /// As [`Digests::of`].
    pub fn ahead<'a>(&'a self, g: &'a Globals) -> Ahead<'a> {
        g.terms().settle();
        Ahead {
            shared: g.terms().shared(),
            items: Installed::of(g),
            kept: self.of(g).kept,
        }
    }
}

impl<'a> Ahead<'a> {
    pub fn items(&self) -> Installed<'a> {
        self.items
    }

    /// An arena in which one thread reads the session's terms. What it adds there is dropped with the arena.
    pub fn terms(&self) -> Terms {
        Terms::over(self.shared)
    }

    /// The hashes of `item`: of a definition's interface and body, or a declaration's one. `None`: there is no such item, or its body is withheld and may yet be given.
    pub fn of(&self, terms: &Terms, item: ItemRef) -> Option<(Digest, Option<Digest>)> {
        let (kept, bound) = (self.kept, BoundNamesToo(&self.items));
        let names: &dyn RefNames = if kept.bound_names {
            &bound
        } else {
            &self.items
        };
        Some(match item {
            ItemRef::Def(d) => {
                let def = self.items.def(d)?;
                let iface = kept.ifaces.at(d.0, || iface_hash_of(terms, names, def));
                let def = Some(def).filter(|def| def.body != DefBody::Withheld)?;
                let body = kept.bodies.at(d.0, || body_hash_of(terms, names, def));
                (iface, Some(body))
            }
            ItemRef::Data(x) => {
                let decl = self.items.data(x)?;
                (kept.datas.at(x.0, || data_hash(terms, names, decl)), None)
            }
            ItemRef::Record(r) => {
                let decl = self.items.record(r)?;
                (
                    kept.records.at(r.0, || record_hash(terms, names, decl)),
                    None,
                )
            }
        })
    }
}

/// The names that [`Items`] gives: a hash made here is kept beside those made there.
impl RefNames for Installed<'_> {
    fn home(&self, it: ItemRef) -> u32 {
        let home = match it {
            ItemRef::Def(d) => self.def(d).map(|it| it.home),
            ItemRef::Data(x) => self.data(x).map(|it| it.home),
            ItemRef::Record(r) => self.record(r).map(|it| it.home),
        };
        home.expect(THERE)
    }
    fn def_name(&self, d: DefId) -> Arc<str> {
        Arc::clone(&self.def(d).expect(THERE).name)
    }
    fn sort_name(&self, s: SortRef) -> Arc<str> {
        let data = self.data(s.data).expect(THERE);
        Arc::clone(&data.sorts[s.sort as usize].name)
    }
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
        let data = self.data(c.data).expect(THERE);
        let con = &data.cons[c.con as usize];
        (data.sorts[con.sort as usize].name.clone(), con.name.clone())
    }
    fn record_name(&self, r: RecordId) -> Arc<str> {
        Arc::clone(&self.record(r).expect(THERE).name)
    }
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
        (self.natives.name(x)).expect("hashed literal's extension is enabled")
    }
}

const THERE: &str = "hashed reference exists";

/// A session's items and the table that keeps their hashes ([`Digests::of`]).
#[derive(Clone, Copy)]
pub struct DigestsOf<'a> {
    terms: &'a Terms,
    items: Items<'a>,
    kept: &'a Digests,
}

impl<'a> DigestsOf<'a> {
    /// The name under which a cache keeps a hash of `item`. `None`: there is no such item.
    pub fn name_of(&self, item: ItemRef) -> Option<&'a Arc<str>> {
        self.items.name_of(item)
    }

    /// What `make` gives. It is handed the names by which references are hashed, and with them whether this table's hashes cover bound names.
    fn made(&self, make: impl FnOnce(&dyn RefNames) -> Digest) -> Digest {
        match self.kept.bound_names {
            true => make(&BoundNamesToo(&self.items)),
            false => make(&self.items),
        }
    }

    /// The hash of definition `d`'s interface: its level arity, its type, whether it is sealed or a symbol, and
    /// a symbol's bound. `None`: there is no definition at `d`.
    pub fn iface_hash(&self, d: DefId) -> Option<Digest> {
        let def = self.items.def(d)?;
        let make = || self.made(|names| iface_hash_of(self.terms, names, def));
        Some(self.kept.ifaces.at(d.0, make))
    }

    pub fn is_a_symbol(&self, d: DefId) -> bool {
        (self.items.def(d)).is_some_and(|it| matches!(it.body, DefBody::Symbol(_)))
    }

    /// The symbols of `d`'s bound, if it is a symbol.
    pub fn bound(&self, d: DefId) -> Option<Vec<DefId>> {
        match self.items.def(d)?.body {
            DefBody::Symbol(bound) => self.terms.symbols_alone(bound),
            _ => None,
        }
    }

    /// `d` with all that it entails, if it is a symbol with a long bound that is no entry of a task's layer.
    pub fn entailed(&self, d: DefId) -> Option<Arc<Entailed>> {
        let kept = || (self.kept.entailed.lock()).unwrap_or_else(PoisonError::into_inner);
        let DefBody::Symbol(written) = self.items.def(d)?.body else {
            return None;
        };
        let (mut parts, mut count) = (Vec::new(), 1);
        let mut part = Some(written);
        while let Some(next) = part.filter(|_| count < A_LONG_BOUND) {
            if let Tm::CofAnd(a, b) = self.terms.get(next) {
                parts.extend([a, b]);
                count += 1;
            }
            part = parts.pop();
        }
        if count < A_LONG_BOUND || Cells::block_of(d.0).is_none() {
            return None;
        }
        if let Some(known) = kept().get(&d.0) {
            return Some(Arc::clone(known));
        }
        let mut todo = self.bound(d)?;
        let mut met = HashSet::<_, BuildHasherDefault<FixedHasher>>::default();
        let mut symbols = vec![d];
        while let Some(next) = todo.pop() {
            if met.insert(next) {
                symbols.push(next);
                todo.extend(self.bound(next)?);
            }
        }
        let made = Arc::new(Entailed {
            symbols: symbols.into(),
            hash: HashWhenAsked::default(),
        });
        Some(Arc::clone(kept().entry(d.0).or_insert(made)))
    }

    /// One hash of the interfaces of those symbols. Each names the symbols of its bound, so two sessions give the same hash for a symbol of one name exactly if
    /// they give each of these names the same interface.
    pub fn entailed_hash(&self, all: &Entailed) -> Digest {
        all.hash.or_made_by(|| {
            let mut h = Sha256::new();
            h.update(b"antt entailed");
            for d in &all.symbols {
                h.update(&self.iface_hash(*d).expect(THERE).0);
            }
            h.finish()
        })
    }

    /// The hash of definition `d`'s body, or of its having none. As [`DigestsOf::iface_hash`].
    pub fn body_hash(&self, d: DefId) -> Option<Digest> {
        let def = self.items.def(d)?;
        let make = || self.made(|names| body_hash_of(self.terms, names, def));
        Some(self.kept.bodies.at(d.0, make))
    }

    /// Definition `d`'s rank (`antt_terms::globals::Def::unfold_rank`): no hash, but what a read of
    /// the kind `antt_terms::trace::ReadKind::Rank` saw.
    pub fn rank(&self, d: DefId) -> Option<u128> {
        Some(self.items.def(d)?.unfold_rank)
    }

    /// The hash of data declaration `x`. `None`: there is none at `x`.
    pub fn data_hash(&self, x: DataId) -> Option<Digest> {
        let decl = self.items.data(x)?;
        let make = || self.made(|names| data_hash(self.terms, names, decl));
        Some(self.kept.datas.at(x.0, make))
    }

    /// The hash of record declaration `r`. `None`: there is none at `r`.
    pub fn record_hash(&self, r: RecordId) -> Option<Digest> {
        let decl = self.items.record(r)?;
        let make = || self.made(|names| record_hash(self.terms, names, decl));
        Some(self.kept.records.at(r.0, make))
    }
}

/// The four CONTENT hashes of what a session has published, each made anew at every call: for whoever asks once.
/// Whoever asks again and again keeps a table ([`Digests`]).
pub trait Hashed {
    /// As [`DigestsOf::iface_hash`].
    fn iface_hash(&self, d: DefId) -> Option<Digest>;
    /// As [`DigestsOf::body_hash`].
    fn body_hash(&self, d: DefId) -> Option<Digest>;
    /// As [`DigestsOf::data_hash`].
    fn data_hash(&self, x: DataId) -> Option<Digest>;
    /// As [`DigestsOf::record_hash`].
    fn record_hash(&self, r: RecordId) -> Option<Digest>;
}

impl Hashed for Globals {
    fn iface_hash(&self, d: DefId) -> Option<Digest> {
        Some(iface_hash_of(self.terms(), self, self.def(d)?))
    }
    fn body_hash(&self, d: DefId) -> Option<Digest> {
        Some(body_hash_of(self.terms(), self, self.def(d)?))
    }
    fn data_hash(&self, x: DataId) -> Option<Digest> {
        Some(data_hash(self.terms(), self, self.data(x)?))
    }
    fn record_hash(&self, r: RecordId) -> Option<Digest> {
        Some(record_hash(self.terms(), self, self.record(r)?))
    }
}

/// [`Hashed`], with a cache's hashes, which see binders' names and sharing: for whoever holds two sessions, or two readings of one item, to the same nodes.
pub trait HashedAsStored {
    fn iface_hash(&self, d: DefId) -> Option<Digest>;
    fn body_hash(&self, d: DefId) -> Option<Digest>;
    fn data_hash(&self, x: DataId) -> Option<Digest>;
    fn record_hash(&self, r: RecordId) -> Option<Digest>;
}

impl HashedAsStored for Globals {
    fn iface_hash(&self, d: DefId) -> Option<Digest> {
        Some(iface_hash_of(
            self.terms(),
            &BoundNamesToo(self),
            self.def(d)?,
        ))
    }
    fn body_hash(&self, d: DefId) -> Option<Digest> {
        Some(body_hash_of(
            self.terms(),
            &BoundNamesToo(self),
            self.def(d)?,
        ))
    }
    fn data_hash(&self, x: DataId) -> Option<Digest> {
        Some(data_hash(self.terms(), &BoundNamesToo(self), self.data(x)?))
    }
    fn record_hash(&self, r: RecordId) -> Option<Digest> {
        Some(record_hash(
            self.terms(),
            &BoundNamesToo(self),
            self.record(r)?,
        ))
    }
}

/// The content hash of `def`'s interface. `terms` and `names` must be those of the session that holds the definition.
/// That is why this is private, and other modules ask by id.
fn iface_hash_of(terms: &Terms, names: &dyn RefNames, def: &Def) -> Digest {
    iface_hash(terms, names, (def.home, def.level_params), def.ty, def.body)
}

/// [`RefNames::home`] of the item that is hashed.
fn own_home(names: &dyn RefNames, home: u32, h: &mut Sha256) {
    if names.bound_names_too() {
        h.u32(home);
    }
}

/// The content hash of `def`'s body, or of there being none. As [`iface_hash_of`].
fn body_hash_of(terms: &Terms, names: &dyn RefNames, def: &Def) -> Digest {
    match def.body {
        DefBody::Checked(body) => body_hash(terms, names, body),
        DefBody::Assumed => no_body_hash(b"antt def assumed"),
        DefBody::Sealed => no_body_hash(b"antt def sealed"),
        DefBody::Symbol(_) => no_body_hash(b"antt def symbol"),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", def.body.term()),
    }
}

/// What a cache keeps in place of a hash for a number that was read, such as a definition's place among its module's definitions: the
/// number, in the first eight bytes.
pub fn rank_read(rank: u64) -> Digest {
    let mut read = [0; 32];
    read[..8].copy_from_slice(&rank.to_be_bytes());
    Digest(read)
}

/// As [`rank_read`], for a definition's rank (`antt_terms::trace::ReadKind::Rank`), which has sixteen bytes.
pub fn unfold_rank_read(rank: u128) -> Digest {
    let mut read = [0; 32];
    read[..16].copy_from_slice(&rank.to_be_bytes());
    Digest(read)
}

/// What stands in for the body hash of a definition with no body (`DefBody::Assumed`,
/// `DefBody::Sealed`): one fixed, domain-separated digest for each kind — it has no content, and a
/// trace that found the definition opaque holds exactly as long as it stays of that kind.
fn no_body_hash(kind: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.bytes(kind);
    h.finish()
}

/// The content hash of a definition's body (domain-separated from interfaces and declarations).
fn body_hash(terms: &Terms, names: &dyn RefNames, body: TmId) -> Digest {
    let mut h = Sha256::new();
    h.bytes(b"antt def body");
    hash_term_into(terms, names, body, &mut h);
    h.finish()
}

/// The content hash of a definition's interface: its level arity and its type. A sealed constant's is
/// made under a domain string of its own, because a reference to it has another type than a reference
/// to a definition that declares the same type.
fn iface_hash(
    terms: &Terms,
    names: &dyn RefNames,
    (home, level_params): (u32, u32),
    ty: TmId,
    body: DefBody,
) -> Digest {
    let mut h = Sha256::new();
    h.bytes(match body {
        DefBody::Sealed => b"antt sealed iface".as_slice(),
        DefBody::Symbol(_) => b"antt symbol iface",
