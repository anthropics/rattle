// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The BINARY form of a sequence of admitted kernel items — what a checked-module artifact's body
//! holds (antt-elab's `artifact.rs`, docs/packaging.md §4.3a) in place of core text, so that
//! loading a module costs one linear pass over compact node records instead of lexing, parsing
//! and scope-checking its printed terms.
//!
//! What is encoded is exactly what the text body carried: every admitted item (definition, data
//! declaration, record) in an order a reader can admit one by one, each with its names, its
//! level parameters and ITS TERMS — for a definition the sub-DAG of the session arena reachable
//! from its type and body, for a data declaration the sub-DAG reachable from its SIGNATURE's
//! terms (`DataSig`, exactly as the kernel's `prepare_data` received it: nothing derived is stored, the
//! reader's kernel derives again), for a record its `RecordSig`. Nodes are written in the order of
//! a walk from the item's roots ([`as_written`]), numbered from 0, a child always before its parent,
//! so sharing inside an item is kept node for node and a re-loaded item has the
//! kernel's interface/body hashes of the item that was encoded (the hash encoding writes a node
//! reached twice as a back-reference: `antt_terms::trace`).
//!
//! The layout is [`antt_bytes::items`]'s.
//!
//! DECODING goes through the kernel's public front door only: names and levels are interned
//! with `Terms::name`/`Terms::level` once per file, external references are resolved once each by
//! stable name (`Globals::lookup`, `lookup_data`, a sort's constructors — the
//! lookups the text scope checker makes per occurrence), every node enters the arena through
//! `Terms::add` (whose older-children check is the structural validation), and each item is handed
//! to `Globals::prepare_*` exactly as the text front end hands it. Anything wrong with the bytes is
//! an error before the item it is in is prepared; nothing here admits anything — the caller runs
//! Phase B (`Session::load_items`). The items of a body that is read whole ([`decode`]) share their
//! equal nodes, but for those that are marked [`tag::OWN`].
//!
//! A check that uses the cache admits what it loads from it on trust, so for such a check the
//! reader and writer are
//! trusted to round-trip, which the cache's writers verify of each body they make ([`read_back`]).
//! `antt check --no-cache` reads no such bytes.

use crate::digest::Installed;
use crate::hashed::{Map, Set, TextMap};
use antt_bytes::bytes::{put_str, put_uint};
pub use antt_bytes::items::{DecodeError, MAGIC, Ref, tag};
use antt_bytes::items::{PNode, Reader, itag, put_ref, read_pnode};
use antt_terms::Globals;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{DataName, DefBody, ItemRef, PreparedItem};
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{
    ConRef, DataId, DefId, Draft, Ix, LevelId, Name, RecordId, SortRef, Terms, Tm, TmId, Written,
};

// ============================================================================ references

/// What the writer and the reader see of a session.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    terms: &'a Terms,
    items: Installed<'a>,
    names: &'a Globals,
}

impl<'a> Source<'a> {
    pub fn of(g: &'a Globals) -> Source<'a> {
        let (terms, items) = (g.terms(), Installed::of(g));
        Source {
            terms,
            items,
            names: g,
        }
    }

    fn lookup(&self, name: &str) -> Option<DefId> {
        self.names.lookup(name)
    }

    fn lookup_data(&self, name: &str) -> Option<DataName> {
        self.names.lookup_data(name)
    }
}

// ============================================================================ encoding

/// Why a sequence of items cannot be encoded.
#[derive(Debug)]
pub enum NotEncodable {
    /// a term holds a metavariable (never admitted — an API misuse)
    Term(String),
    /// the caller has no `DataSig` for a data declaration it asks to encode
    NoSignature(String),
}

/// Lists of the nodes reachable from items' roots, kept under those roots, for a caller that
/// encodes and reads back the same items more than once. FOR ONE SESSION's items only: with
/// another session's they can make the encoder panic or the read-back refuse, no worse.
#[derive(Default)]
pub struct NodeLists(
    std::cell::RefCell<Map<Box<[TmId]>, Nodes>>,
    std::sync::Arc<Map<DefId, Vec<DefId>>>,
);

/// One list of nodes, shared by those who hold it.
type Nodes = std::sync::Arc<[TmId]>;

impl NodeLists {
    /// For a caller that writes these definitions by their types alone, each with the definitions with no body to which its body leads.
    pub fn leaving_out(bodies: std::sync::Arc<Map<DefId, Vec<DefId>>>) -> NodeLists {
        NodeLists(Default::default(), bodies)
    }

    fn of(&self, ts: &Terms, roots: &[TmId]) -> Nodes {
        let kept = self.0.borrow().get(roots).cloned();
        kept.unwrap_or_else(|| self.with_places(ts, roots).0)
    }

    /// [`NodeLists::of`], and the place of each node in the list.
    fn with_places(&self, ts: &Terms, roots: &[TmId]) -> (Nodes, Map<TmId, u32>) {
        if let Some(kept) = self.0.borrow().get(roots) {
            return (kept.clone(), kept.iter().copied().zip(0..).collect());
        }
        let (made, places) = as_written(ts, roots);
        let made: Nodes = made.into();
        self.0.borrow_mut().insert(roots.into(), made.clone());
        (made, places)
    }
}

/// The nodes reachable from `roots` in the order in which an item's node records are written: root after root, each node behind its children, and those from
/// left to right. It does not turn on where the nodes lie in the arena, so an item is written alike whatever it shares with other items. And the place of each.
fn as_written(ts: &Terms, roots: &[TmId]) -> (Vec<TmId>, Map<TmId, u32>) {
    let (mut places, mut written) = (Map::new(), Vec::new());
    let mut work: Vec<(TmId, bool)> = roots.iter().rev().map(|&t| (t, false)).collect();
    // (terms have no cycle, so a node that is met again has been written)
    while let Some((t, children_written)) = work.pop() {
        if children_written {
            places.insert(t, written.len() as u32);
            written.push(t);
        } else if !places.contains_key(&t) {
            work.push((t, true));
            let children = work.len();
            ts.each_child(t, &mut |c| work.push((c, false)));
            work[children..].reverse();
        }
    }
    (written, places)
}

/// Which of a definition's `nodes`, which stand [`as_written`] at `places`, get [`tag::OWN`].
fn its_own(ts: &Terms, roots: &[TmId], nodes: &[TmId], places: &Map<TmId, u32>) -> Vec<bool> {
    let (mut own, mut children) = (vec![false; nodes.len()], Vec::new());
    (roots.iter()).for_each(|root| own[places[root] as usize] = true);
    for &t in nodes {
        let a_record_type = matches!(ts.get(t), Tm::RecTy(_));
        ts.push_children_under(t, 0, &mut children);
        let bound = |&(_, binders): &(TmId, u32)| binders > 0 || a_record_type;
        (children.drain(..).filter(bound)).for_each(|(c, _)| own[places[&c] as usize] = true);
    }
    for (at, &t) in nodes.iter().enumerate() {
        let mut it = own[at];
        ts.each_child(t, &mut |c| it = it || own[places[&c] as usize]);
        own[at] = it;
    }
    own
}

/// Every term of a data signature, in the order its item lists them as roots.
fn data_roots(sig: &DataSig) -> Vec<TmId> {
    let mut roots: Vec<TmId> = sig.params.iter().map(|(_, t)| *t).collect();
    for s in &sig.sorts {
        roots.extend(s.indices.iter().map(|(_, t)| *t));
    }
    for c in &sig.cons {
        for f in &c.fields {
            match f {
                FieldSig::Ext { ty, .. } => roots.push(*ty),
                FieldSig::Rec { doms, indices, .. } => {
                    roots.extend(doms.iter().map(|(_, t)| *t));
                    roots.extend(indices.iter().copied());
                }
            }
        }
        roots.extend(c.target_indices.iter().copied());
        for (phi, m) in &c.boundary {
            roots.push(*phi);
            roots.push(*m);
        }
    }
    roots
}

/// A telescope as the arena holds it: names and types in order.
type Telescope = Vec<(Name, TmId)>;

/// An admitted record's parameter and field telescopes.
fn record_telescopes(ts: &Terms, decl: &antt_terms::record::RecordDecl) -> (Telescope, Telescope) {
    let run = |fs: antt_terms::syntax::Fields| (0..fs.len()).map(|k| ts.field(fs, k)).collect();
    (run(decl.params), run(decl.fields))
}

struct Encoder<'g> {
    g: Source<'g>,
    lists: &'g NodeLists,
    strings: Vec<String>,
    string_ix: TextMap<String, u32>,
    levels: Vec<Level>,
    level_ix: TextMap<Level, u32>,
    refs: Vec<Ref>,
    ref_ix: TextMap<Ref, u32>,
    /// the items being encoded, by session id → their position in the file
    local_defs: Map<DefId, u32>,
    local_datas: Map<DataId, u32>,
    local_records: Map<RecordId, u32>,
    /// what has been written already, by session id, with its index in `string_ix`, `level_ix` or
    /// `ref_ix`: only a first occurrence builds its name
    names_met: Map<Name, u32>,
    levels_met: Map<LevelId, u32>,
    defs_met: Map<DefId, u32>,
    sorts_met: Map<SortRef, u32>,
    cons_met: Map<ConRef, u32>,
    records_met: Map<RecordId, u32>,
}

impl<'g> Encoder<'g> {
    fn string(&mut self, s: &str) -> u32 {
        if let Some(&i) = self.string_ix.get(s) {
            return i;
        }
        let i = self.strings.len() as u32;
        self.strings.push(s.to_string());
        self.string_ix.insert(s.to_string(), i);
        i
    }
    fn name(&mut self, n: Name) -> u32 {
        if let Some(&i) = self.names_met.get(&n) {
            debug_assert_eq!(Some(&i), self.string_ix.get(&*self.g.terms.name_str(n)));
            return i;
        }
        let s = self.g.terms.name_str(n);
        let i = self.string(&s);
        self.names_met.insert(n, i);
        i
    }
    fn level_value(&mut self, l: Level) -> u32 {
        if let Some(&i) = self.level_ix.get(&l) {
            return i;
        }
        let i = self.levels.len() as u32;
        self.levels.push(l.clone());
        self.level_ix.insert(l, i);
        i
    }
    fn level(&mut self, l: LevelId) -> u32 {
        if let Some(&i) = self.levels_met.get(&l) {
            debug_assert_eq!(Some(&i), self.level_ix.get(&self.g.terms.get_level(l)));
            return i;
        }
        let v = self.g.terms.get_level(l);
        let i = self.level_value(v);
        self.levels_met.insert(l, i);
        i
    }
    fn reference(&mut self, r: Ref) -> u32 {
        if let Some(&i) = self.ref_ix.get(&r) {
            return i;
        }
        let i = self.refs.len() as u32;
        self.refs.push(r.clone());
        self.ref_ix.insert(r, i);
        i
    }
    fn def_named(&self, d: DefId) -> Ref {
        match self.local_defs.get(&d) {
            Some(&k) => Ref::LocalDef(k),
            None => Ref::Def(
                (self.g.items.def(d))
                    .expect("an admitted definition")
                    .name
                    .to_string(),
            ),
        }
    }
    fn def_ref(&mut self, d: DefId) -> u32 {
        if let Some(&i) = self.defs_met.get(&d) {
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.def_named(d)));
            return i;
        }
        let i = self.reference(self.def_named(d));
        self.defs_met.insert(d, i);
        i
    }
    fn sort_named(&self, s: SortRef) -> Ref {
        match self.local_datas.get(&s.data) {
            Some(&k) => Ref::LocalSort(k, s.sort),
            None => Ref::Sort(
                (self
                    .g
                    .items
                    .data(s.data)
                    .expect("an admitted declaration")
                    .sorts[s.sort as usize]
                    .name)
                    .to_string(),
            ),
        }
    }
    fn sort_ref(&mut self, s: SortRef) -> u32 {
        if let Some(&i) = self.sorts_met.get(&s) {
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.sort_named(s)));
            return i;
        }
        let i = self.reference(self.sort_named(s));
        self.sorts_met.insert(s, i);
        i
    }
    fn con_named(&self, c: ConRef) -> Ref {
        match self.local_datas.get(&c.data) {
            Some(&k) => Ref::LocalCon(k, c.con),
            None => {
                let decl = self.g.items.data(c.data).expect("an admitted declaration");
                let con = &decl.cons[c.con as usize];
                Ref::Con(
                    decl.sorts[con.sort as usize].name.to_string(),
                    con.name.to_string(),
                )
            }
        }
    }
    fn con_ref(&mut self, c: ConRef) -> u32 {
        if let Some(&i) = self.cons_met.get(&c) {
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.con_named(c)));
            return i;
        }
        let i = self.reference(self.con_named(c));
        self.cons_met.insert(c, i);
        i
    }
    fn record_named(&self, r: RecordId) -> Ref {
        match self.local_records.get(&r) {
            Some(&k) => Ref::LocalRecord(k),
            None => Ref::Record(
                (self.g.items.record(r))
                    .expect("an admitted record")
                    .name
                    .to_string(),
            ),
        }
    }
    fn record_ref(&mut self, r: RecordId) -> u32 {
        if let Some(&i) = self.records_met.get(&r) {
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.record_named(r)));
            return i;
        }
        let i = self.reference(self.record_named(r));
        self.records_met.insert(r, i);
        i
    }

    /// The N node records of the sub-DAG reachable from `roots`; returns the index map for
    /// writing the roots and signature terms after them.
    fn nodes(
        &mut self,
        out: &mut Vec<u8>,
        (roots, first): (&[TmId], usize),
        item: &str,
    ) -> Result<Map<TmId, u32>, NotEncodable> {
        let (nodes, index) = self.lists.with_places(self.g.terms, roots);
        // (a root comes after all that it reaches)
        for root in &roots[..first] {
            put_uint(out, u64::from(index[root]) + 1);
        }
        put_uint(out, nodes.len() as u64);
        // (only a definition has a first root, its type; the other items share nothing)
        let own = (first > 0).then(|| its_own(self.g.terms, roots, &nodes, &index));
        for (i, &t) in nodes.iter().enumerate() {
            let at = out.len();
            self.encode_node(out, t, i as u32, &index, item)?;
            if own.as_ref().is_none_or(|own| own[i]) {
                out[at] |= tag::OWN;
            }
        }
        Ok(index)
    }

    fn encode_node(
        &mut self,
        out: &mut Vec<u8>,
        t: TmId,
        me: u32,
        index: &Map<TmId, u32>,
        item: &str,
    ) -> Result<(), NotEncodable> {
        let ts = self.g.terms;
        // a child: its back-distance (children are earlier in the file by construction)
        let ch = |out: &mut Vec<u8>, c: TmId| {
            let ci = index[&c];
            debug_assert!(ci < me, "a child is written before its parent");
            put_uint(out, u64::from(me - ci));
        };
        macro_rules! node {
            ($tag:expr $(, $c:expr)*) => {{
                out.push($tag);
                $( ch(out, $c); )*
            }};
        }
        let args_run = |out: &mut Vec<u8>, a: antt_terms::syntax::Args| {
            put_uint(out, a.len() as u64);
            for k in 0..a.len() {
                ch(out, ts.arg(a, k));
            }
        };
        match ts.get(t) {
            Tm::Var(Ix(i)) => {
                out.push(tag::VAR);
                put_uint(out, u64::from(i));
            }
            Tm::Def(d, ls) => {
                out.push(tag::DEF);
                let r = self.def_ref(d);
                put_uint(out, u64::from(r));
                self.level_args(out, ls);
            }
            Tm::Let(x, a, d, u) => {
                out.push(tag::LET);
                let xi = self.name(x);
                put_uint(out, u64::from(xi));
                ch(out, a);
                ch(out, d);
                ch(out, u);
            }
            Tm::The(a, u) => node!(tag::THE, a, u),
            Tm::Type(l) => {
                out.push(tag::TYPE);
                let li = self.level(l);
                put_uint(out, u64::from(li));
            }
            Tm::Pi(x, a, b) => {
                out.push(tag::PI);
                let xi = self.name(x);
                put_uint(out, u64::from(xi));
                ch(out, a);
                ch(out, b);
            }
            Tm::Lam(x, b) => {
                out.push(tag::LAM);
                let xi = self.name(x);
                put_uint(out, u64::from(xi));
                ch(out, b);
            }
            Tm::App(f, u) => node!(tag::APP, f, u),
            Tm::RecTy(fs) | Tm::Rec(fs) => {
                out.push(if matches!(ts.get(t), Tm::RecTy(_)) {
                    tag::RECTY
                } else {
                    tag::REC
                });
                put_uint(out, fs.len() as u64);
                for k in 0..fs.len() {
                    let (f, a) = ts.field(fs, k);
                    let fi = self.name(f);
                    put_uint(out, u64::from(fi));
                    ch(out, a);
                }
            }
            Tm::Proj(u, f) => {
                out.push(tag::PROJ);
                ch(out, u);
                let fi = self.name(f);
                put_uint(out, u64::from(fi));
            }
            Tm::Meta(_) => {
                return Err(NotEncodable::Term(format!("{item}: a metavariable")));
            }
            Tm::DataTy(s, ls) => {
                out.push(tag::DATATY);
                let r = self.sort_ref(s);
                put_uint(out, u64::from(r));
                self.level_args(out, ls);
            }
            Tm::Con(c, a) => {
                out.push(tag::CON);
                let r = self.con_ref(c);
                put_uint(out, u64::from(r));
                args_run(out, a);
            }
            Tm::Lit(l) => {
                let lit = ts.get_lit(l);
                let ext = (self.g.items.natives.name(lit.ext))
                    .expect("an admitted literal's extension is enabled");
                out.push(tag::LIT);
                let ei = self.string(ext);
                put_uint(out, u64::from(ei));
                put_uint(out, lit.bytes.len() as u64);
                out.extend_from_slice(&lit.bytes);
            }
            Tm::Elim(s, ls) => {
                out.push(tag::ELIM);
                let r = self.sort_ref(s);
                put_uint(out, u64::from(r));
                self.level_args(out, ls);
            }
            Tm::PathCon(c, ls) => {
                out.push(tag::PATHCON);
                let r = self.con_ref(c);
                put_uint(out, u64::from(r));
                self.level_args(out, ls);
            }
            Tm::RecordTy(r, ls) => {
                out.push(tag::RECORDTY);
                let ri = self.record_ref(r);
                put_uint(out, u64::from(ri));
                self.level_args(out, ls);
            }
            Tm::IType => out.push(tag::ITYPE),
            Tm::I0 => out.push(tag::I0),
            Tm::I1 => out.push(tag::I1),
            Tm::CofType => out.push(tag::COFTYPE),
            Tm::CofEq(a, b) => node!(tag::COFEQ, a, b),
            Tm::CofAnd(a, b) => node!(tag::COFAND, a, b),
            Tm::CofOr(a, b) => node!(tag::COFOR, a, b),
            Tm::CofTop => out.push(tag::COFTOP),
            Tm::CofBot => out.push(tag::COFBOT),
            Tm::CofSym(d) => {
                out.push(tag::COFSYM);
                let r = self.def_ref(d);
                put_uint(out, u64::from(r));
            }
            Tm::PrfType(a) => node!(tag::PRFTYPE, a),
            Tm::Prf => out.push(tag::PRF),
            Tm::Bind(x, a) | Tm::ILam(x, a) | Tm::CLam(x, a) | Tm::Ext(x, a) | Tm::ExtLam(x, a) => {
                out.push(match ts.get(t) {
                    Tm::Bind(..) => tag::BIND,
                    Tm::ILam(..) => tag::ILAM,
                    Tm::CLam(..) => tag::CLAM,
                    Tm::Ext(..) => tag::EXT,
                    _ => tag::EXTLAM,
                });
                let xi = self.name(x);
                put_uint(out, u64::from(xi));
                ch(out, a);
            }
            Tm::LamP(a, b) => node!(tag::LAMP, a, b),
            Tm::ExtBody(a, b) => node!(tag::EXTBODY, a, b),
            Tm::ExtApp(a) => {
                out.push(tag::EXTAPP);
                args_run(out, a);
            }
            Tm::SubTy(a, b, c) => node!(tag::SUBTY, a, b, c),
            Tm::InS(a) => node!(tag::INS, a),
            Tm::OutS(a) => node!(tag::OUTS, a),
            Tm::Sys(a) => {
                out.push(tag::SYS);
                args_run(out, a);
            }
            Tm::Coe(a, b, c, d) => node!(tag::COE, a, b, c, d),
            Tm::FCoe(a, b, c, d) => node!(tag::FCOE, a, b, c, d),
            Tm::TCoe(a) => {
                out.push(tag::TCOE);
                args_run(out, a);
            }
            Tm::Spec(a) => {
                out.push(tag::SPEC);
                args_run(out, a);
            }
            Tm::HCom(a) => {
                out.push(tag::HCOM);
                args_run(out, a);
            }
            Tm::V(a, b, c, d) => node!(tag::V, a, b, c, d),
            Tm::VIn(a) => {
                out.push(tag::VIN);
                args_run(out, a);
            }
            Tm::VProj(a) => {
                out.push(tag::VPROJ);
                args_run(out, a);
            }
            Tm::Box(a) => {
                out.push(tag::BOX);
                args_run(out, a);
            }
            Tm::Cap(a) => {
                out.push(tag::CAP);
                args_run(out, a);
            }
        }
        Ok(())
    }

    fn level_args(&mut self, out: &mut Vec<u8>, ls: antt_terms::syntax::LevelArgs) {
        put_uint(out, ls.len() as u64);
        for k in 0..ls.len() {
            let id = self.g.terms.level_arg_id(ls, k);
            let li = self.level(id);
            put_uint(out, u64::from(li));
        }
    }
}

fn put_level(out: &mut Vec<u8>, l: &Level) {
    let (n, params) = l.summands();
    put_uint(out, n);
    put_uint(out, params.len() as u64);
    for &(p, off) in params {
        put_uint(out, u64::from(p.0));
        put_uint(out, off);
    }
}

/// Encode `items` (admitted items of `g`, in an order each comes after every item of the list it
/// mentions) as one body. `data_sig` supplies the signature each data declaration was admitted
/// from (the kernel keeps only what it derived from it). The items' own names and their external
/// references' are written as the kernel has them.
pub fn encode(
    g: &Globals,
    items: &[ItemRef],
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
) -> Result<Vec<u8>, NotEncodable> {
    encode_with(&NodeLists::default(), Source::of(g), items, data_sig)
}

/// [`encode`], reusing and adding to `lists`.
pub fn encode_with(
    lists: &NodeLists,
    g: Source<'_>,
    items: &[ItemRef],
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
) -> Result<Vec<u8>, NotEncodable> {
    let mut e = Encoder {
        g,
        lists,
        strings: Vec::new(),
        string_ix: TextMap::default(),
        levels: Vec::new(),
        level_ix: TextMap::default(),
        refs: Vec::new(),
        ref_ix: TextMap::default(),
        local_defs: Map::new(),
        local_datas: Map::new(),
        local_records: Map::new(),
        names_met: Map::new(),
        levels_met: Map::new(),
        defs_met: Map::new(),
        sorts_met: Map::new(),
        cons_met: Map::new(),
        records_met: Map::new(),
    };
    for (k, it) in items.iter().enumerate() {
        match *it {
            ItemRef::Def(d) => e.local_defs.insert(d, k as u32),
            ItemRef::Data(x) => e.local_datas.insert(x, k as u32),
            ItemRef::Record(r) => e.local_records.insert(r, k as u32),
        };
    }
    let ts = g.terms;
    // items first (they discover the tables), into their own buffer
    let mut body: Vec<u8> = Vec::new();
    put_uint(&mut body, items.len() as u64);
    for it in items {
        match *it {
            ItemRef::Def(d) => {
                let def = g.items.def(d).expect("an admitted definition");
                let stated = lists.1.get(&d);
                let bd = def.body.held().filter(|_| stated.is_none());
                body.push(match def.body {
                    _ if stated.is_some() => itag::STATED,
                    DefBody::Checked(_) => itag::DEF,
                    DefBody::Assumed => itag::ASSUMED,
                    DefBody::Sealed => itag::SEALED,
                    DefBody::Symbol(_) => itag::SYMBOL,
                    DefBody::Withheld => unreachable!("{:?}: it unwinds", def.body.term()),
                });
                let ni = e.string(&def.name);
                put_uint(&mut body, u64::from(ni));
                put_uint(&mut body, def.level_names.len() as u64);
                for ln in def.level_names.iter() {
                    let li = e.string(ln);
                    put_uint(&mut body, u64::from(li));
                }
                let roots: Vec<TmId> = [def.ty].into_iter().chain(bd).collect();
                let index = e.nodes(&mut body, (&roots, 1), &def.name)?;
                for root in roots {
                    put_uint(&mut body, u64::from(index[&root]));
                }
                if let Some(rests_on) = stated {
                    put_uint(&mut body, rests_on.len() as u64);
                    for below in rests_on {
                        let at = e.def_ref(*below);
                        put_uint(&mut body, u64::from(at));
                    }
                }
            }
            ItemRef::Data(x) => {
                let decl = g.items.data(x).expect("an admitted declaration");
                let name = decl.sorts[0].name.to_string();
                let sig = data_sig(x).ok_or_else(|| NotEncodable::NoSignature(name.clone()))?;
                body.push(itag::DATA);
                let index = e.nodes(&mut body, (&data_roots(&sig), 0), &name)?;
                let node = |body: &mut Vec<u8>, t: TmId| put_uint(body, u64::from(index[&t]));
                // the signature
                put_uint(&mut body, sig.level_names.len() as u64);
                for ln in &sig.level_names {
                    let li = e.string(ln);
                    put_uint(&mut body, u64::from(li));
                }
                let lv = e.level_value(sig.level.clone());
                put_uint(&mut body, u64::from(lv));
                put_uint(&mut body, sig.params.len() as u64);
                for (pn, pt) in &sig.params {
                    let si = e.string(pn);
                    put_uint(&mut body, u64::from(si));
                    node(&mut body, *pt);
                }
                put_uint(&mut body, sig.sorts.len() as u64);
                for s in &sig.sorts {
                    let si = e.string(&s.name);
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, s.indices.len() as u64);
                    for (iname, it) in &s.indices {
                        let ii = e.string(iname);
                        put_uint(&mut body, u64::from(ii));
                        node(&mut body, *it);
                    }
                }
                put_uint(&mut body, sig.cons.len() as u64);
                for c in &sig.cons {
                    let ci = e.string(&c.name);
                    put_uint(&mut body, u64::from(ci));
                    put_uint(&mut body, c.fields.len() as u64);
                    for f in &c.fields {
                        match f {
                            FieldSig::Ext { name, ty } => {
                                body.push(itag::FIELD_EXT);
                                let fi = e.string(name);
                                put_uint(&mut body, u64::from(fi));
                                node(&mut body, *ty);
                            }
                            FieldSig::Rec {
                                name,
                                doms,
                                sort,
                                indices,
                            } => {
                                body.push(itag::FIELD_REC);
                                let fi = e.string(name);
                                put_uint(&mut body, u64::from(fi));
                                put_uint(&mut body, doms.len() as u64);
                                for (dn, dt) in doms {
                                    let di = e.string(dn);
                                    put_uint(&mut body, u64::from(di));
                                    node(&mut body, *dt);
                                }
                                put_uint(&mut body, u64::from(*sort));
                                put_uint(&mut body, indices.len() as u64);
                                for it in indices {
                                    node(&mut body, *it);
                                }
                            }
                        }
                    }
                    put_uint(&mut body, u64::from(c.sort));
                    put_uint(&mut body, c.target_indices.len() as u64);
                    for it in &c.target_indices {
                        node(&mut body, *it);
                    }
                    put_uint(&mut body, c.dims.len() as u64);
                    for dn in &c.dims {
                        let di = e.string(dn);
                        put_uint(&mut body, u64::from(di));
                    }
                    put_uint(&mut body, c.boundary.len() as u64);
                    for (phi, m) in &c.boundary {
                        node(&mut body, *phi);
                        node(&mut body, *m);
                    }
                }
            }
            ItemRef::Record(r) => {
                let decl = g.items.record(r).expect("an admitted record");
                body.push(itag::RECORD);
                let (params, fields) = record_telescopes(ts, decl);
                let roots: Vec<TmId> = params.iter().chain(&fields).map(|(_, t)| *t).collect();
                let index = e.nodes(&mut body, (&roots, 0), &decl.name)?;
                let ni = e.string(&decl.name);
                put_uint(&mut body, u64::from(ni));
                put_uint(&mut body, decl.level_names.len() as u64);
                for ln in decl.level_names.iter() {
                    let li = e.string(ln);
                    put_uint(&mut body, u64::from(li));
                }
                let lv = e.level_value(decl.level.clone());
                put_uint(&mut body, u64::from(lv));
                put_uint(&mut body, params.len() as u64);
                for (pn, pt) in &params {
                    let si = e.name(*pn);
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, u64::from(index[pt]));
                }
                put_uint(&mut body, fields.len() as u64);
                for (fname, ft) in &fields {
                    let si = e.name(*fname);
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, u64::from(index[ft]));
                }
            }
        }
    }
    // a reference may name a string not yet in the table
    let refs = std::mem::take(&mut e.refs);
    for r in &refs {
        match r {
            Ref::Def(n) | Ref::Sort(n) | Ref::Record(n) => {
                e.string(n);
            }
            Ref::Con(s, n) => {
                e.string(s);
                e.string(n);
            }
            _ => {}
        }
    }
    let mut out: Vec<u8> = Vec::with_capacity(body.len() + 4096);
    out.extend_from_slice(MAGIC);
    put_uint(&mut out, e.strings.len() as u64);
    for s in &e.strings {
        put_str(&mut out, s);
    }
    put_uint(&mut out, e.levels.len() as u64);
    for l in &e.levels {
        put_level(&mut out, l);
    }
    put_uint(&mut out, refs.len() as u64);
    for r in &refs {
        put_ref(&mut out, r, |name| e.string_ix[name]);
    }
    out.extend_from_slice(&body);
    Ok(out)
}

// ============================================================================ decoding

/// What decoding a body produced: the items, PREPARED in file order (ids minted, blocks frozen,
/// data declarations derived — nothing checked or admitted), each with its name for reporting,
/// and the signature each data declaration was prepared from.
pub struct Decoded {
    pub items: Vec<PreparedItem>,
    /// per item: its name (a data declaration's first sort)
    pub names: Vec<String>,
    pub data_sigs: Vec<(DataId, DataSig)>,
}

/// A reference as the reader resolved it: an installed item's id, or a position in this file.
#[derive(Clone, Copy, Debug)]
enum Target {
    Def(DefId),
    Sort(SortRef),
    /// with the constructor's field count, for the arity of a `Con` node naming it
    Con(ConRef, u32),
    Record(RecordId),
    LocalDef(u32),
    LocalSort(u32, u32),
    LocalCon(u32, u32),
    LocalRecord(u32),
}

/// A reference's kind, for a refusal's message.
fn kind_of(t: Target) -> &'static str {
    match t {
        Target::Def(_) | Target::LocalDef(_) => "a definition",
        Target::Sort(_) | Target::LocalSort(..) => "a sort",
        Target::Con(..) | Target::LocalCon(..) => "a constructor",
        Target::Record(_) | Target::LocalRecord(_) => "a record",
    }
}

struct Decoder<'a> {
    r: Reader<'a>,
    /// what the name of every item of the bytes must begin with ([`decode`])
    under: &'a str,
    strings: Vec<&'a str>,
    /// per string: its interned name, from the first term that uses it as one (a binder's, a
    /// field's). Most strings of a table are items' and references' full names, which no term holds
    /// and which would only take room in the session's arena
    names: Vec<Option<Name>>,
    levels: Vec<Level>,
    level_ids: Vec<LevelId>,
    /// per reference of the table: what it resolved to. `None`: nothing yet, in a body that is read item by item ([`Opened`])
    targets: Vec<Option<Target>>,
    /// of such a body, the references: each is resolved when an item first uses it
    refs: &'a [Ref],
    /// the id of each item prepared so far, by file position
    local: Vec<Option<ItemRef>>,
    /// while a data declaration's nodes are decoded: its position and the id it will get (its
    /// boundary terms may name its own sorts and earlier constructors)
    current_data: Option<(u32, DataId)>,
    /// per data item of this file prepared so far: each constructor's field count (for the arity
    /// of a later item's `Con` node naming it)
    local_cons: Map<u32, Vec<u32>>,
    /// the native extensions this session has enabled, by name
    natives: Vec<(&'static str, antt_terms::native::ExtIx)>,
    /// `None`: nodes are written one by one
    runs: Option<Runs>,
    /// the node in hand has a part that is not written yet
    above_new: bool,
}

/// The runs that one reading has put into the arena, by their entries: each is put there once.
#[derive(Default)]
struct Runs {
    levels: Map<Box<[LevelId]>, antt_terms::syntax::LevelArgs>,
    args: Map<Box<[TmId]>, antt_terms::syntax::Args>,
    fields: Map<Box<[(Name, TmId)]>, antt_terms::syntax::Fields>,
    /// the nodes of the statement of the definition that holds the body of the seal in hand, each with whether it has [`tag::OWN`]; the seal shares those that do
    stated: Vec<(TmId, bool)>,
    /// which records of the item in hand have [`tag::OWN`]
    marks: Vec<bool>,
    /// The new nodes of the item in hand, and the runs that name them: laid out while other hands write, and written at once.
    draft: Draft,
    new_args: Vec<antt_terms::syntax::Args>,
    new_fields: Vec<antt_terms::syntax::Fields>,
    /// nothing is shared: nodes only go through `draft`
    shares_nothing: bool,
}

impl Runs {
    fn write(&mut self, ts: &Terms) -> Written {
        let at = ts.write_draft(&mut self.draft);
        if self.shares_nothing {
            self.new_args.clear();
            self.new_fields.clear();
        }
        for run in self.new_args.drain(..).map(|it| at.args(it)) {
            let entries = (0..run.len()).map(|k| ts.arg(run, k)).collect();
            self.args.entry(entries).or_insert(run);
        }
        for run in self.new_fields.drain(..).map(|it| at.fields(it)) {
            let entries = (0..run.len()).map(|k| ts.field(run, k)).collect();
            self.fields.entry(entries).or_insert(run);
        }
        at
    }
}

fn once<T: Eq + std::hash::Hash, R: Copy>(
    made: Option<&mut Map<Box<[T]>, R>>,
    entries: Vec<T>,
    make: impl FnOnce(&[T]) -> R,
) -> R {
    let Some(made) = made else {
        return make(&entries);
    };
    if let Some(&run) = made.get(&entries[..]) {
        return run;
    }
    let run = make(&entries);
    made.insert(entries.into(), run);
    run
}

impl<'a> Decoder<'a> {
    fn string(&mut self) -> Result<&'a str, DecodeError> {
        let i = self.r.index(self.strings.len(), "string")?;
        Ok(self.strings[i])
    }
    /// A kernel name, an item's own.
    fn kernel_name(&mut self) -> Result<String, DecodeError> {
        let name = self.string()?;
        if !name.starts_with(self.under) {
            return Err(self.r.err(format!(
                "the item `{name}` is not named under the module these bytes belong to"
            )));
        }
        Ok(name.to_string())
    }
    fn name(&mut self, ts: &Terms) -> Result<Name, DecodeError> {
        let i = self.r.index(self.names.len(), "string")?;
        Ok(*self.names[i].get_or_insert_with(|| ts.name(self.strings[i])))
    }
    fn level_id(&mut self) -> Result<LevelId, DecodeError> {
        let i = self.r.index(self.level_ids.len(), "level")?;
        Ok(self.level_ids[i])
    }
    /// A declaration's universe, which may mention only the declaration's `nparams` level
    /// parameters. (The kernel's scope pass asks the same on trust. Here it is refused
    /// at decoding, before anything is prepared.)
    fn declared_level(&mut self, nparams: usize) -> Result<Level, DecodeError> {
        let i = self.r.index(self.levels.len(), "level")?;
        let l = self.levels[i].clone();
        if !l.params_below(nparams as u32) {
            return Err(self.r.err(format!(
                "a declaration's universe `{l}` names a level parameter it does not have (it has {nparams})"
            )));
        }
        Ok(l)
    }
    fn target(&mut self, rx: &dyn Receiver) -> Result<Target, DecodeError> {
        let i = self.r.index(self.targets.len(), "reference")?;
        if self.targets[i].is_none() {
            self.targets[i] = (self.refs.get(i)).and_then(|it| resolve(rx.source(), it).ok());
        }
        self.targets[i].ok_or_else(|| {
            self.r.err(format!(
                "reference {i} of the file's table names an item that the session does not hold"
            ))
        })
    }
    fn local_item(&self, k: u32) -> Result<ItemRef, DecodeError> {
        self.local
            .get(k as usize)
            .copied()
            .flatten()
            .ok_or_else(|| {
                self.r.err(format!(
                    "a reference to item {k}, which is not an earlier item of this file"
                ))
            })
    }
    fn def_id(&mut self, rx: &dyn Receiver) -> Result<DefId, DecodeError> {
        match self.target(rx)? {
            Target::Def(d) => Ok(d),
            Target::LocalDef(k) => match self.local_item(k)? {
                ItemRef::Def(d) => Ok(d),
                _ => Err(self.r.err(format!("item {k} is not a definition"))),
            },
            t => Err(self
                .r
                .err(format!("{} where a definition is expected", kind_of(t)))),
        }
    }
    fn local_data(&self, k: u32) -> Result<DataId, DecodeError> {
        if let Some((me, id)) = self.current_data
            && me == k
        {
            return Ok(id);
        }
        match self.local_item(k)? {
            ItemRef::Data(x) => Ok(x),
            _ => Err(self.r.err(format!("item {k} is not a data declaration"))),
        }
    }
    fn sort_ref(&mut self, rx: &dyn Receiver) -> Result<SortRef, DecodeError> {
        match self.target(rx)? {
            Target::Sort(s) => Ok(s),
            Target::LocalSort(k, sort) => Ok(SortRef {
                data: self.local_data(k)?,
                sort,
            }),
            t => Err(self
                .r
                .err(format!("{} where a sort is expected", kind_of(t)))),
        }
    }
    /// A constructor reference and, where it is known (an installed declaration's, or an
    /// earlier item's of this file), its field count — `None` only for the declaration whose own
    /// nodes are being read, whose boundary terms the kernel's shape check polices.
    fn con_ref(&mut self, rx: &dyn Receiver) -> Result<(ConRef, Option<u32>), DecodeError> {
        match self.target(rx)? {
            Target::Con(c, nfields) => Ok((c, Some(nfields))),
            Target::LocalCon(k, con) => {
                let data = self.local_data(k)?;
                let nfields =
                    match self.local_cons.get(&k) {
                        Some(cons) => Some(*cons.get(con as usize).ok_or_else(|| {
                            self.r.err(format!("item {k} has no constructor {con}"))
                        })?),
                        None => None,
                    };
                Ok((ConRef { data, con }, nfields))
            }
            t => Err(self
                .r
                .err(format!("{} where a constructor is expected", kind_of(t)))),
        }
    }
    fn record_id(&mut self, rx: &dyn Receiver) -> Result<RecordId, DecodeError> {
        match self.target(rx)? {
            Target::Record(r) => Ok(r),
            Target::LocalRecord(k) => match self.local_item(k)? {
                ItemRef::Record(r) => Ok(r),
                _ => Err(self.r.err(format!("item {k} is not a record"))),
            },
            t => Err(self
                .r
                .err(format!("{} where a record is expected", kind_of(t)))),
        }
    }

    /// Item `k`'s N node records, each handed to `rx`; returns the handle of each file index.
    fn nodes(&mut self, rx: &mut dyn Receiver, k: usize) -> Result<Vec<TmId>, DecodeError> {
        self.first_nodes(rx, k, usize::MAX, &[])
    }

    /// [`Self::nodes`], the first `most` of them. `held`: those at the beginning that an earlier call has read.
    fn first_nodes(
        &mut self,
        rx: &mut dyn Receiver,
        k: usize,
        most: usize,
        held: &[TmId],
    ) -> Result<Vec<TmId>, DecodeError> {
        let n = (self.r.uint()? as usize).min(most);
        if n > self.r.left() {
            return Err(self.r.err(format!(
                "{n} nodes in a body of {} bytes",
                self.r.bytes.len()
            )));
        }
        let (mut ids, mut new): (Vec<TmId>, _) = (Vec::with_capacity(n), Vec::new());
        self.runs.iter_mut().for_each(|it| it.marks.clear());
        for i in 0..n {
            let marked = (self.r.bytes.get(self.r.pos)).is_some_and(|t| t & tag::OWN != 0);
            self.above_new = false;
            let tm = self.decode_node(rx, i, &ids)?;
            ids.push(match (held.get(i), &mut self.runs) {
                (Some(&held), _) if same_node(rx.terms(), tm, rx.terms().get(held)) => held,
                (Some(_), _) => {
                    return Err(self.r.err(format!("node {i} is not the one that came in")));
                }
                (None, None) => rx.node(k, i, tm).map_err(|m| self.r.err(m))?,
                (None, Some(runs)) if runs.shares_nothing => rx.terms().draft(&mut runs.draft, tm),
                (None, Some(runs)) => {
                    let had = (!marked && !self.above_new).then(|| rx.shared(k, tm));
                    let stated = (runs.stated.get(i))
                        .filter(|it| it.1 && !self.above_new)
                        .filter(|it| same_node(rx.terms(), tm, rx.terms().get(it.0)));
                    let had = stated.map(|it| Ok(it.0)).or(had);
                    runs.marks.push(marked);
                    had.unwrap_or(Err(None)).unwrap_or_else(|nth| {
                        new.extend((!marked).then_some((i, nth)));
                        rx.terms().draft(&mut runs.draft, tm)
                    })
                }
            });
        }
        if let Some(runs) = &mut self.runs {
            let at = runs.write(rx.terms());
            ids.iter_mut().for_each(|t| *t = at.tm(*t));
            (new.into_iter()).for_each(|(i, nth)| rx.may_be_shared(k, ids[i], nth));
        }
        Ok(ids)
    }

    fn child(&mut self, i: usize, ids: &[TmId]) -> Result<TmId, DecodeError> {
        let d = self.r.uint()? as usize;
        if d == 0 || d > i {
            return Err(self.r.err(format!("node {i}: a child at distance {d}")));
        }
        self.above_new |= ids[i - d].is_scratch();
        Ok(ids[i - d])
    }

    fn level_args(&mut self, ts: &Terms) -> Result<antt_terms::syntax::LevelArgs, DecodeError> {
        let n = self.r.uint()? as usize;
        if n > self.r.left() {
            return Err(self.r.err("a level-argument run longer than the body"));
        }
        let mut ls = Vec::with_capacity(n);
        for _ in 0..n {
            ls.push(self.level_id()?);
        }
        let made = self.runs.as_mut().map(|runs| &mut runs.levels);
        Ok(once(made, ls, |ls| ts.level_args_once(ls)))
    }

    /// A run of children whose length satisfies `ok` (the shape `Terms::add` asserts, checked
    /// here so that a bad body is an error, not a panic).
    fn run(
        &mut self,
        ts: &Terms,
        i: usize,
        ids: &[TmId],
        what: &str,
        ok: impl Fn(usize) -> bool,
    ) -> Result<antt_terms::syntax::Args, DecodeError> {
        let n = self.r.uint()? as usize;
        // (entries may repeat one child, so `i` does not bound `n`; the bytes left do)
        if n > self.r.left() || !ok(n) {
            return Err(self.r.err(format!("node {i}: a {what} run of length {n}")));
        }
        let mut xs = Vec::with_capacity(n);
        for _ in 0..n {
            xs.push(self.child(i, ids)?);
        }
        let Some(runs) = &mut self.runs else {
            return Ok(ts.args(&xs));
        };
        if xs.is_empty() {
            return Ok(antt_terms::syntax::Args::NONE);
        }
        if let Some(run) = (!self.above_new).then(|| runs.args.get(&xs[..])).flatten() {
            return Ok(*run);
        }
        self.above_new = true;
        let run = ts.draft_args(&mut runs.draft, &xs);
        runs.new_args.push(run);
        Ok(run)
    }

    fn decode_node(
        &mut self,
        rx: &dyn Receiver,
        i: usize,
        ids: &[TmId],
    ) -> Result<Tm, DecodeError> {
        let ts = rx.terms();
        let t = self.r.u8()? & !tag::OWN;
        Ok(match t {
            tag::VAR => Tm::Var(Ix(self.r.u32()?)),
            tag::DEF => {
                let d = self.def_id(rx)?;
                Tm::Def(d, self.level_args(ts)?)
            }
            tag::LET => {
                let x = self.name(ts)?;
                Tm::Let(
                    x,
                    self.child(i, ids)?,
                    self.child(i, ids)?,
                    self.child(i, ids)?,
                )
            }
            tag::THE => Tm::The(self.child(i, ids)?, self.child(i, ids)?),
            tag::TYPE => Tm::Type(self.level_id()?),
            tag::PI => {
                let x = self.name(ts)?;
                Tm::Pi(x, self.child(i, ids)?, self.child(i, ids)?)
            }
            tag::LAM => {
                let x = self.name(ts)?;
                Tm::Lam(x, self.child(i, ids)?)
            }
            tag::APP => Tm::App(self.child(i, ids)?, self.child(i, ids)?),
            tag::RECTY | tag::REC => {
                let n = self.r.uint()? as usize;
                if n > self.r.left() {
                    return Err(self.r.err(format!("node {i}: {n} fields")));
                }
                let mut fs = Vec::with_capacity(n);
                for _ in 0..n {
                    let f = self.name(ts)?;
                    fs.push((f, self.child(i, ids)?));
                }
                let fs = match &mut self.runs {
                    Some(runs) if !fs.is_empty() && !runs.fields.contains_key(&fs[..]) => {
                        self.above_new = true;
                        let run = ts.draft_fields(&mut runs.draft, &fs);
                        runs.new_fields.push(run);
                        run
                    }
                    runs => once(runs.as_mut().map(|it| &mut it.fields), fs, |fs| {
                        ts.fields(fs)
                    }),
                };
                if t == tag::RECTY {
                    Tm::RecTy(fs)
                } else {
                    Tm::Rec(fs)
                }
            }
            tag::PROJ => {
                let u = self.child(i, ids)?;
                Tm::Proj(u, self.name(ts)?)
            }
            tag::DATATY => {
                let s = self.sort_ref(rx)?;
                Tm::DataTy(s, self.level_args(ts)?)
            }
            tag::LIT => {
                // by the extension's NAME, among those this session has enabled; whether the
                // payload is one of its literals is the kernel's scope pass to say, as for any term
                let name = self.string()?;
                let Some(&(_, ext)) = self.natives.iter().find(|(n, _)| *n == name) else {
                    return Err(self.r.err(format!(
                        "node {i}: a literal of the native extension `{name}`, which this session has not enabled"
                    )));
                };
                let n = self.r.uint()? as usize;
                let bytes = self.r.take(n)?;
                Tm::Lit(
                    ts.lit(antt_terms::syntax::Lit {
                        ext,
                        bytes: bytes.into(),
                    })
                    .0,
                )
            }
            tag::CON => {
                // a point constructor carries exactly its fields (the text front end's arity
                // rule; nothing in the kernel's scope pass re-checks it)
                let (c, nfields) = self.con_ref(rx)?;
                let fields = self
                    .run(ts, i, ids, "field", |n| {
                        nfields.is_none_or(|f| f as usize == n)
                    })
                    .map_err(|mut e| {
                        if let Some(f) = nfields {
                            e.message += &format!(" (the constructor takes {f} field(s))");
                        }
                        e
                    })?;
                Tm::Con(c, fields)
            }
            tag::ELIM => {
                let s = self.sort_ref(rx)?;
                Tm::Elim(s, self.level_args(ts)?)
            }
            tag::PATHCON => {
                let (c, _) = self.con_ref(rx)?;
                Tm::PathCon(c, self.level_args(ts)?)
            }
            tag::RECORDTY => {
                let r = self.record_id(rx)?;
                Tm::RecordTy(r, self.level_args(ts)?)
            }
            tag::ITYPE => Tm::IType,
            tag::I0 => Tm::I0,
            tag::I1 => Tm::I1,
            tag::COFTYPE => Tm::CofType,
            tag::COFEQ => Tm::CofEq(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFAND => Tm::CofAnd(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFOR => Tm::CofOr(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFTOP => Tm::CofTop,
            tag::COFBOT => Tm::CofBot,
            tag::COFSYM => Tm::CofSym(self.def_id(rx)?),
            tag::PRFTYPE => Tm::PrfType(self.child(i, ids)?),
            tag::PRF => Tm::Prf,
            tag::BIND => {
                let x = self.name(ts)?;
                Tm::Bind(x, self.child(i, ids)?)
            }
            tag::ILAM => {
                let x = self.name(ts)?;
                Tm::ILam(x, self.child(i, ids)?)
            }
            tag::CLAM => {
                let x = self.name(ts)?;
                Tm::CLam(x, self.child(i, ids)?)
            }
            tag::LAMP => Tm::LamP(self.child(i, ids)?, self.child(i, ids)?),
            tag::EXT => {
                let x = self.name(ts)?;
                Tm::Ext(x, self.child(i, ids)?)
            }
            tag::EXTBODY => Tm::ExtBody(self.child(i, ids)?, self.child(i, ids)?),
            tag::EXTLAM => {
                let x = self.name(ts)?;
                Tm::ExtLam(x, self.child(i, ids)?)
            }
            tag::EXTAPP => Tm::ExtApp(self.run(ts, i, ids, "extension-application", |n| n >= 2)?),
            tag::SUBTY => Tm::SubTy(
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
            ),
            tag::INS => Tm::InS(self.child(i, ids)?),
            tag::OUTS => Tm::OutS(self.child(i, ids)?),
            tag::SYS => Tm::Sys(self.run(ts, i, ids, "system", |n| n % 2 == 0)?),
            tag::COE => Tm::Coe(
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
            ),
            tag::FCOE => Tm::FCoe(
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
            ),
            tag::TCOE => Tm::TCoe(self.run(ts, i, ids, "tcoe", |n| n >= 4)?),
            tag::SPEC => Tm::Spec(self.run(ts, i, ids, "tcoe's line", |n| n >= 1)?),
            tag::HCOM => Tm::HCom(self.run(ts, i, ids, "hcom", |n| n >= 4 && n % 2 == 0)?),
            tag::V => Tm::V(
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
            ),
            tag::VIN => Tm::VIn(self.run(ts, i, ids, "vin", |n| n == 6)?),
            tag::VPROJ => Tm::VProj(self.run(ts, i, ids, "vproj", |n| n == 5)?),
            tag::BOX => Tm::Box(self.run(ts, i, ids, "box", |n| n >= 4 && (n - 4) % 3 == 0)?),
            tag::CAP => Tm::Cap(self.run(ts, i, ids, "cap", |n| n >= 4 && n % 2 == 0)?),
            other => return Err(self.r.err(format!("node {i}: unknown term tag {other}"))),
        })
    }

    fn node_ix(&mut self, ids: &[TmId]) -> Result<TmId, DecodeError> {
        let i = self.r.index(ids.len(), "node")?;
        Ok(ids[i])
    }

    /// (name, term) pairs: a parameter or index telescope, a field's domains.
    fn telescope(&mut self, ids: &[TmId]) -> Result<Vec<(String, TmId)>, DecodeError> {
        let n = self.r.uint()? as usize;
        if n > self.r.left() {
            return Err(self.r.err("a telescope longer than the body"));
        }
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            let x = self.string()?.to_string();
            v.push((x, self.node_ix(ids)?));
        }
        Ok(v)
    }

    fn level_names(&mut self) -> Result<Vec<String>, DecodeError> {
        let n = self.r.uint()? as usize;
        if n > self.r.left() {
            return Err(self.r.err("more level parameters than bytes"));
        }
        (0..n).map(|_| self.string().map(str::to_string)).collect()
    }

    fn node_list(&mut self, ids: &[TmId]) -> Result<Vec<TmId>, DecodeError> {
        let n = self.r.uint()? as usize;
        if n > self.r.left() {
            return Err(self.r.err("a term list longer than the body"));
        }
        (0..n).map(|_| self.node_ix(ids)).collect()
    }

    fn data_sig(&mut self, ids: &[TmId]) -> Result<DataSig, DecodeError> {
        let level_names = self.level_names()?;
        let level = self.declared_level(level_names.len())?;
        let params = self.telescope(ids)?;
        let ns = self.r.uint()? as usize;
        if ns > self.r.left() {
            return Err(self.r.err("more sorts than bytes"));
        }
        let mut sorts = Vec::with_capacity(ns);
        for _ in 0..ns {
            let name = self.kernel_name()?;
            let indices = self.telescope(ids)?;
            sorts.push(SortSig { name, indices });
        }
        let nc = self.r.uint()? as usize;
        if nc > self.r.left() {
            return Err(self.r.err("more constructors than bytes"));
        }
        let mut cons = Vec::with_capacity(nc);
        for _ in 0..nc {
            // (a constructor's kernel name carries its module like a sort's: mapped alike)
            let name = self.kernel_name()?;
            let nf = self.r.uint()? as usize;
            if nf > self.r.left() {
                return Err(self.r.err("more fields than bytes"));
            }
            let mut fields = Vec::with_capacity(nf);
            for _ in 0..nf {
                fields.push(match self.r.u8()? {
                    itag::FIELD_EXT => {
                        let name = self.string()?.to_string();
                        FieldSig::Ext {
                            name,
                            ty: self.node_ix(ids)?,
                        }
                    }
                    itag::FIELD_REC => {
                        let name = self.string()?.to_string();
                        let doms = self.telescope(ids)?;
                        let sort = self.r.u32()?;
                        let indices = self.node_list(ids)?;
                        FieldSig::Rec {
                            name,
                            doms,
                            sort,
                            indices,
                        }
                    }
                    other => return Err(self.r.err(format!("unknown field tag {other}"))),
                });
            }
            let sort = self.r.u32()?;
            let target_indices = self.node_list(ids)?;
            let nd = self.r.uint()? as usize;
            if nd > self.r.left() {
                return Err(self.r.err("more dimensions than bytes"));
            }
            let dims: Vec<String> = (0..nd)
                .map(|_| self.string().map(str::to_string))
                .collect::<Result<_, _>>()?;
            let nb = self.r.uint()? as usize;
            if nb > self.r.left() {
                return Err(self.r.err("more faces than bytes"));
            }
            let mut boundary = Vec::with_capacity(nb);
            for _ in 0..nb {
                boundary.push((self.node_ix(ids)?, self.node_ix(ids)?));
            }
            cons.push(ConSig {
                name,
                fields,
                sort,
                target_indices,
                dims,
                boundary,
            });
        }
        Ok(DataSig {
            level_names,
            level,
            params,
            sorts,
            cons,
        })
    }

    fn record_sig(&mut self, ids: &[TmId]) -> Result<RecordSig, DecodeError> {
        let name = self.kernel_name()?;
        let level_names = self.level_names()?;
        let level = self.declared_level(level_names.len())?;
        let params = self.telescope(ids)?;
        let fields = self.telescope(ids)?;
        Ok(RecordSig {
            name,
            level_names,
            level,
            params,
            fields,
        })
    }
}

/// A data signature names its OWN declaration by id only where the text front end could have
/// written it — in a constructor's boundary terms (`crate::data`'s markers and provisional
/// constructors), as one of its sorts or an EARLIER constructor, indices in range — and nowhere
/// else: not in a parameter, index, field or target type, where an own sort would be the
/// non-positive occurrence the text front end refuses as `NotStrictlyPositive` and the kernel's
/// signature check refuses when the item is CHECKED. Checked here so that the kernel's
/// derivation, which runs at prepare time before any check, never meets an index no front end
/// could have produced, and so that under trusted admission (no signature check) a body cannot
/// install a signature shape the text body could not even spell. An admitted signature never
/// has such a reference, so an honest file never fails this.
fn own_references_ok(ts: &Terms, sig: &DataSig, own: DataId) -> Result<(), String> {
    let nsorts = sig.sorts.len() as u32;
    let names_own = |tm: Tm| match tm {
        Tm::DataTy(s, _) | Tm::Elim(s, _) => s.data == own,
        Tm::Con(c, _) | Tm::PathCon(c, _) => c.data == own,
        _ => false,
    };
    // outside the boundaries: no self-reference at all
    let mut outside: Vec<TmId> = sig.params.iter().map(|(_, t)| *t).collect();
    for s in &sig.sorts {
        outside.extend(s.indices.iter().map(|(_, t)| *t));
    }
    for c in &sig.cons {
        for f in &c.fields {
            match f {
                FieldSig::Ext { ty, .. } => outside.push(*ty),
                FieldSig::Rec { doms, indices, .. } => {
                    outside.extend(doms.iter().map(|(_, t)| *t));
                    outside.extend(indices.iter().copied());
                }
            }
        }
        outside.extend(c.target_indices.iter().copied());
    }
    // Every node reachable from `roots` and not walked before, checked by `ok`. One set serves all
    // the walks, so K constructors sharing an N-node face cost N, not K times N. That is sound because
    // each walk's test is weaker than the one before: no own reference, then none to k or later.
    let mut seen = Set::new();
    let mut walk = |roots: &[TmId], ok: &dyn Fn(Tm) -> Result<(), String>| -> Result<(), String> {
        let mut work: Vec<TmId> = roots.to_vec();
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            ok(ts.get(t))?;
            ts.each_child(t, &mut |c| work.push(c));
        }
        Ok(())
    };
    walk(&outside, &|tm| {
        if names_own(tm) {
            Err("a data signature names its own declaration outside a boundary (a non-positive occurrence)".into())
        } else {
            Ok(())
        }
    })?;
    // inside constructor k's boundary: its sorts, and constructors before k
    for (k, c) in sig.cons.iter().enumerate() {
        let roots: Vec<TmId> = c.boundary.iter().flat_map(|(p, m)| [*p, *m]).collect();
        walk(&roots, &|tm| match tm {
            Tm::DataTy(s, _) | Tm::Elim(s, _) if s.data == own && s.sort >= nsorts => Err(format!(
                "a boundary names sort {} of a declaration with {nsorts}",
                s.sort
            )),
            Tm::Con(r, _) | Tm::PathCon(r, _) if r.data == own && r.con as usize >= k => {
                Err(format!(
                    "constructor {k}'s boundary names constructor {}, which is not earlier",
                    r.con
                ))
            }
            _ => Ok(()),
        })?;
    }
    Ok(())
}

/// Resolve an external reference in `g`'s tables (an installed item — the module it belongs to was
/// loaded or elaborated before this one), or keep a local one for the item decoder.
fn resolve(g: Source<'_>, r: &Ref) -> Result<Target, String> {
    Ok(match r {
        Ref::Def(n) => Target::Def(
            g.lookup(n)
                .ok_or_else(|| format!("no definition `{n}` is installed"))?,
        ),
        Ref::Sort(n) => match g.lookup_data(n) {
            Some(DataName::Sort(s)) => Target::Sort(s),
            _ => return Err(format!("no data type `{n}` is installed")),
        },
        Ref::Con(sn, cn) => match g.lookup_data(sn) {
            Some(DataName::Sort(s)) => {
                let decl = g.items.data(s.data).expect("an installed declaration");
                let con = (decl.sorts[s.sort as usize].cons.iter().copied())
                    .find(|&c| *decl.cons[c as usize].name == **cn)
                    .ok_or_else(|| format!("data type `{sn}` has no constructor `{cn}`"))?;
                let c = ConRef { data: s.data, con };
                Target::Con(c, decl.cons[con as usize].fields.len() as u32)
            }
            _ => return Err(format!("no data type `{sn}` is installed")),
        },
        Ref::Record(n) => match g.lookup_data(n) {
            Some(DataName::Record(r)) => Target::Record(r),
            _ => return Err(format!("no record `{n}` is installed")),
        },
        Ref::LocalDef(k) => Target::LocalDef(*k),
        Ref::LocalSort(k, s) => Target::LocalSort(*k, *s),
        Ref::LocalCon(k, c) => Target::LocalCon(*k, *c),
        Ref::LocalRecord(k) => Target::LocalRecord(*k),
    })
}

type Tables<'a> = antt_bytes::items::Tables<'a, Level>;

fn read_tables<'a>(r: &mut Reader<'a>) -> Result<Tables<'a>, DecodeError> {
    antt_bytes::items::read_tables(r, &|n, summands| {
        let summands = Vec::from_iter(summands.iter().map(|&(p, k)| (LevelParam(p), k)));
        Level::from_summands(n, &summands)
    })
}

/// The strings of a body among which its own items' names stand, and the names of the other bodies' items that it mentions.
pub fn names_in(bytes: &[u8]) -> Result<(Vec<&str>, Vec<String>), DecodeError> {
    let Tables {
        mut strings, refs, ..
    } = read_tables(&mut Reader { bytes, pos: 0 })?;
    let (mut items, mut cons) = (Vec::new(), Vec::new());
    for it in refs {
        match it {
            Ref::Def(name) | Ref::Sort(name) | Ref::Record(name) => items.push(name),
            Ref::Con(sort, con) => {
                items.push(sort);
                cons.push(con);
            }
            _ => {}
        }
    }
    let outside: crate::hashed::Set<&str> = items.iter().chain(&cons).map(|it| &**it).collect();
    strings.retain(|it| !outside.contains(it));
    Ok((strings, items))
}

/// Where the items [`read_items`] reads go: prepared in a session for admission ([`decode`]), or held
/// against the items the bytes were encoded from ([`read_back`]). The bytes are read by the same
/// code either way, so what the writer verified is what a load will do.
trait Receiver {
    fn terms(&self) -> &Terms;
    fn source(&self) -> Source<'_>;
    /// Node record `i` of item `k` as read, its children the handles returned for earlier
    /// records. Returns the handle by which later records, and the item, refer to it.
    fn node(&mut self, k: usize, i: usize, tm: Tm) -> Result<TmId, String>;
    /// An earlier item's node that item `k` may take for `tm`. `Err`: there is none; with the first like it and its number, if that is known by now.
    fn shared(&mut self, _k: usize, _tm: Tm) -> Result<TmId, Option<(TmId, u32)>> {
        Err(None)
    }
    /// Item `k` has written this node, for which [`Receiver::shared`] had none.
    fn may_be_shared(&mut self, _k: usize, _node: TmId, _nth: Option<(TmId, u32)>) {}
    /// Called for each reference of the file's table as resolved, before any item is read.
    fn external(&self, t: Target) -> Result<(), String>;
    /// The id item `k`, a data declaration, will bear: its boundary terms may name it.
    fn data_id(&self, k: usize) -> Result<DataId, String>;
    fn definition(
        &mut self,
        k: usize,
        name: String,
        level_names: Vec<String>,
        ty: TmId,
        body: DefBody,
    ) -> Result<DefId, String>;
    /// Of the definition that comes next, whose body was left out.
    fn rests_on(&mut self, these: Vec<DefId>) -> Result<(), String>;
    fn data(&mut self, k: usize, sig: DataSig) -> Result<DataId, String>;
    fn record(&mut self, k: usize, sig: RecordSig) -> Result<RecordId, String>;
    /// Called once after the last of the `n` items.
    fn finish(&mut self, n: usize) -> Result<(), String>;
}

/// The numbers that the definitions of one body get as they are prepared (`antt_terms::globals::Def::unfold_rank`): the first gets
/// `first`, each later one one more, and none more than `last`. So of two definitions of the body conversion unfolds first the one that
/// stands later in it, whichever of the two has the greater id. Once the body is read, or refused, the definitions that the session prepares
/// next get `after`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numbering {
    pub first: u128,
    pub last: u128,
    pub after: u128,
}

/// The [`Receiver`] of [`decode`]: each item handed to the kernel's `prepare_*`.
struct Preparing<'g> {
    g: &'g mut Globals,
    /// `first`: the number of the definition that comes next
    numbering: Option<Numbering>,
    /// of a definition that comes by its statement ([`Part::Statement`])
    rests_on: Vec<DefId>,
    /// The nodes that this reading has made, for later items to share: the first of a kind, with its hash, the last item that took it, and how many more that item
    /// has taken. Two records of ONE item never get one node, since a cache's hash sees what an item's terms share.
    made: Vec<Option<(TmId, u32, u32, u32)>>,
    /// how many of these are taken
    rows: usize,
    /// the others, by the first and their number
    again: Map<(TmId, u32), TmId>,
    out: Decoded,
}

fn sum_of(tm: Tm) -> u32 {
    use std::hash::BuildHasher;
    (antt_terms::store::FixedState::default().hash_one(tm) >> 32) as u32
}

impl Preparing<'_> {
    /// Where such a node stands in `made`, or else is to stand.
    fn row(&self, tm: Option<Tm>, sum: u32) -> Result<usize, usize> {
        let last = self.made.len() - 1;
        let mut row = sum as usize & last;
        while let Some(it) = self.made[row] {
            if it.1 == sum && tm.is_some_and(|tm| self.g.terms().get(it.0) == tm) {
                return Ok(row);
            }
            row = (row + 1) & last;
        }
        Err(row)
    }

    /// Room for one more.
    fn widen(&mut self) {
        self.rows += 1;
        if 2 * self.rows > self.made.len() {
            let wider = vec![None; 2 * self.made.len()];
            for it in std::mem::replace(&mut self.made, wider)
                .into_iter()
                .flatten()
            {
                let row = self.row(None, it.1).expect_err("nothing is sought");
                self.made[row] = Some(it);
            }
        }
    }
}

impl Receiver for Preparing<'_> {
    fn terms(&self) -> &Terms {
        self.g.terms()
    }
    fn source(&self) -> Source<'_> {
        Source::of(self.g)
    }
    fn node(&mut self, _: usize, _: usize, tm: Tm) -> Result<TmId, String> {
        Ok(self.g.terms().add(tm))
    }
    fn shared(&mut self, k: usize, tm: Tm) -> Result<TmId, Option<(TmId, u32)>> {
        let row = self.row(Some(tm), sum_of(tm)).map_err(|_| None)?;
        let (first, _, taken_by, more) = self.made[row].as_mut().expect("a full row");
        if std::mem::replace(taken_by, k as u32) != k as u32 {
            *more = 0;
            return Ok(*first);
        }
        *more += 1;
        let nth = (*first, *more);
        self.again.get(&nth).copied().ok_or(Some(nth))
    }
    fn may_be_shared(&mut self, k: usize, node: TmId, nth: Option<(TmId, u32)>) {
        let tm = self.g.terms().get(node);
        let sum = sum_of(tm);
        let nth = nth.or_else(|| match self.row(Some(tm), sum) {
            Ok(row) => {
                let (first, .., more) = self.made[row].as_mut().expect("a full row");
                *more += 1;
                Some((*first, *more))
            }
            Err(row) => {
                self.made[row] = Some((node, sum, k as u32, 0));
                self.widen();
                None
            }
        });
        nth.inspect(|nth| _ = self.again.entry(*nth).or_insert(node));
    }
    fn external(&self, _: Target) -> Result<(), String> {
        Ok(())
    }
    fn data_id(&self, _: usize) -> Result<DataId, String> {
        Ok(self.g.next_data_id())
    }
    fn definition(
        &mut self,
        _: usize,
        name: String,
        level_names: Vec<String>,
        ty: TmId,
        body: DefBody,
    ) -> Result<DefId, String> {
        let lrefs: Vec<&str> = level_names.iter().map(String::as_str).collect();
        if let Some(n) = &mut self.numbering {
            self.g.set_unfold_rank(n.first);
            n.first = n.last.min(n.first.saturating_add(1));
        }
        let p = match body {
            DefBody::Checked(body) => self.g.prepare_definition(&name, &lrefs, ty, body),
            DefBody::Assumed => self.g.prepare_assumed_definition(&name, &lrefs, ty),
            DefBody::Sealed => self.g.prepare_sealed_definition(&name, &lrefs, ty),
            DefBody::Symbol(_) if !lrefs.is_empty() || self.g.terms().get(ty) != Tm::CofType => {
                return Err(format!(
                    "`{name}` reads as a proposition symbol with level parameters, or of another sort than 𝔽: the file is malformed"
                ));
            }
            DefBody::Symbol(bound) => self.g.prepare_symbol(&name, bound),
            DefBody::Withheld => {
                (self.g).prepare_withheld_definition(&name, &lrefs, ty, &self.rests_on)
            }
        };
        let id = p.id();
        self.out.items.push(PreparedItem::Def(p));
        self.out.names.push(name);
        Ok(id)
    }
    fn rests_on(&mut self, these: Vec<DefId>) -> Result<(), String> {
        self.rests_on = these;
        Ok(())
    }
    fn data(&mut self, _: usize, sig: DataSig) -> Result<DataId, String> {
        let name = sig
            .sorts
            .first()
            .map(|s| s.name.clone())
            .unwrap_or_default();
        let p = self.g.prepare_data(sig.clone());
        let id = p.id();
        self.out.data_sigs.push((id, sig));
        self.out.items.push(PreparedItem::Data(p));
        self.out.names.push(name);
        Ok(id)
    }
    fn record(&mut self, _: usize, sig: RecordSig) -> Result<RecordId, String> {
        let p = self.g.prepare_record(&sig);
        let id = p.id();
        self.out.items.push(PreparedItem::Record(p));
        self.out.names.push(sig.name);
        Ok(id)
    }
    fn finish(&mut self, _: usize) -> Result<(), String> {
        Ok(())
    }
}

/// Decode a body into `g`: intern its levels (and each name that a term uses, as it is met), resolve
/// its external references, rebuild every item's terms in the arena and PREPARE each item in file
/// order (nothing is checked or admitted). Every item's name must begin with `under` (a plain string
/// test: for one module's cache file or record, which holds items named under that module only, pass
/// `<module>.` with the dot; `""` allows every name). On an error the items prepared so far are left
/// prepared and the arena's open segment may hold a half-built item: the caller abandons both
/// (`Globals::abandon_prepared`,
/// `Globals::discard_open_terms`), as after a text that stops part-way.
///
/// `bodyless`: whether the bytes may hold a definition with NO body ([`Bodyless`]). `numbering`: the numbers that the definitions get;
/// `None`: each gets the session's number of the moment.
pub fn decode(
    bytes: &[u8],
    g: &mut Globals,
    under: &str,
    bodyless: &Bodyless,
    numbering: Option<Numbering>,
) -> Result<Decoded, DecodeError> {
    let mut rx = Preparing {
        g,
        numbering,
        rests_on: Vec::new(),
        made: vec![
            None;
            (bytes.len() / 64)
                .clamp(1 << 6, 1 << 16)
                .next_power_of_two()
        ],
        rows: 0,
        again: Map::new(),
        out: Decoded {
            items: Vec::new(),
            names: Vec::new(),
            data_sigs: Vec::new(),
        },
    };
    let home = rx.g.set_home(under.len());
    let read = read_items(bytes, &mut rx, under, bodyless, Some(Runs::default()));
    rx.g.set_home(home);
    if let Some(n) = numbering {
        rx.g.set_unfold_rank(n.after);
    }
    read?;
    Ok(rx.out)
}

/// What a reader does with a definition that has no body: an ASSUMPTION, what an axiom is, and what `antt check
/// --allow-holes` admits a declaration with holes by. [`read_items`] is the one place where bytes can
/// bring one into a session, and it refuses the whole body, before anything is admitted, unless
/// its caller says which they are, or takes any.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
