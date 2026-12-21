// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! Lean's declarations, read from the dump that lean/Dump.lean writes. This is the first step: it also puts in the overrides of
//! base/TrOv.lean and declares the twins (twin.rs). After that the declarations don't change, and all threads share them.
//! Terms stay in the dump's format until a thread imports one into its own arena (term.rs).
use crate::term::*;
use crate::util::*;
use std::sync::OnceLock;

/// An interned name. Names compare by number.
pub type Name = u32;
/// A term of the dump. Cx::import makes it a term of a thread.
pub type Raw = u32;

/// The kind of a binder: (x), {x}, ⦃x⦄ or [x].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Bi { Explicit, Implicit, Strict, Inst }
/// The hint that tells Lean's kernel which side of a comparison to unfold first. Regular has the definition's height.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hint { Opaque, Abbrev, Regular(u32) }
/// Lean's reducibility attribute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Red { Reducible, InstanceReducible, ImplicitReducible, Semireducible, Irreducible }

/// Most fields of Ind, Rule and Rec are those of Lean's InductiveVal, RecursorRule and RecursorVal.
pub struct Ind {
    pub params: usize, pub indices: usize, pub all: Vec<Name>, pub ctors: Vec<Name>,
    nested: usize, recursive: bool, pub reflexive: bool,
    /// Declared by 'structure' or 'class': the fields' names, in the constructor's order.
    pub fields: Option<Vec<Name>>,
}
impl Ind {
    /// One constructor, no index, not recursive: Lean has η for it.
    pub fn structure_like(&self) -> bool { self.ctors.len() == 1 && self.indices == 0 && !self.recursive }
}
pub struct Rule { pub ctor: Name, pub fields: usize, pub rhs: Raw }
pub struct Rec {
    pub all: Vec<Name>, pub params: usize, pub indices: usize, pub motives: usize, pub minors: usize,
    pub k: bool, pub rules: Vec<Rule>,
    /// The type of the major premise.
    pub ind: Name,
}
impl Rec {
    /// The position of the major premise.
    pub fn major(&self) -> usize { self.params + self.motives + self.minors + self.indices }
}
pub enum Kind {
    Axiom, Quot,
    Thm(Raw), Opaque(Raw), Def(Raw, Hint),
    Ind(Ind),
    Ctor { ind: Name, params: usize, fields: usize },
    Rec(Rec),
}
/// A projection function of a structure.
#[derive(Clone, Copy)]
pub struct ProjFn { pub ctor: Name, pub params: usize, pub index: usize, pub class: bool }
pub struct Decl {
    pub name: Name, pub module: u32, pub levels: Vec<Name>, pub ty: Raw, pub kind: Kind,
    pub red: Red, pub instance: bool, pub class: bool, pub matcher: bool, pub aux_rec: bool, pub no_confusion: bool,
    pub proj: Option<ProjFn>,
    /// First and last line of the command, if Lean records one.
    pub range: Option<(u32, u32)>,
}
impl Decl {
    /// A definition that unfolds everywhere because of how Lean marks it.
    pub fn open_by_mark(&self) -> bool {
        matches!(self.kind, Kind::Def(..)) && (matches!(self.red, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible) || matches!(self.kind, Kind::Def(_, Hint::Abbrev))
            || self.instance || self.matcher || self.aux_rec || self.no_confusion || self.proj.is_some())
    }
}
pub struct Module {
    pub name: String,
    /// Each comes after those that it uses. An inductive block stands together: types, constructors, recursors.
    pub decls: Vec<Name>,
}

#[derive(Default)]
pub struct Env {
    pub names: Vec<String>,
    ids: Map<String, Name>,
    /// By name; None for a name that is no constant of the dump.
    pub decls: Vec<Option<Decl>>,
    /// In import order.
    pub modules: Vec<Module>,
    cells: &'static [Cell],
    /// The terms of overrides and twins, numbered after cells.
    more: Vec<Cell>,
    /// By name: the definition leads to twin::OPS, through definitions that get twins or are unfolded in place.
    pub reach: Vec<bool>,
    /// From a definition to its twin and the theorem that the two are equal.
    pub twin: Map<Name, (Name, Name)>,
    /// From a twin or its theorem back to the definition.
    pub twinned: Map<Name, Name>,
}
/// The one instance that gets a twin, for proofs by decide over all its elements.
pub const TWINNED_INSTANCE: &str = "ZMod.commRing";
pub static ENV: OnceLock<Env> = OnceLock::new();
pub fn env() -> &'static Env { ENV.get().unwrap() }
pub fn decl(c: Name) -> &'static Decl { env().decls[c as usize].as_ref().unwrap_or_else(|| crate::fail!("missing", "{} isn't in the dump", show(c))) }
pub fn ind(c: Name) -> &'static Ind { if let Kind::Ind(i) = &decl(c).kind { i } else { crate::fail!("ind", "{} isn't an inductive type", show(c)) } }
pub fn find(s: &str) -> Option<Name> { env().ids.get(s).copied().filter(|&c| env().decls[c as usize].is_some()) }
pub fn named(s: &str) -> Name { find(s).unwrap_or_else(|| crate::fail!("missing", "{s} isn't in the dump")) }
pub fn show(c: Name) -> &'static str { &env().names[c as usize] }

// The dump (lean/dump.c) is a list of cells, each of two u32 words. The header has four u64: a magic number, and the cells where the
// declarations, their order and the names start. Each term has a segment of its own, and a Raw is the segment's first cell, which has
// the root and the number of cells. The nodes and levels follow, each after its parts, which it refers to by their cell in the segment.
// A node's first word has its tag in the top four bits.
type Cell = [u32; 2];
const MAGIC: usize = 0x31504d55444e4c;
const APP: u32 = 0; const VAR: u32 = 1; const CONST: u32 = 2; const SORT: u32 = 3; const LAM: u32 = 4; const PI: u32 = 5; const LET: u32 = 6;
const PROJ: u32 = 7; const NAT: u32 = 8; const STR: u32 = 9; const LZERO: u32 = 10; const LSUCC: u32 = 11; const LMAX: u32 = 12;
const LIMAX: u32 = 13; const LPARAM: u32 = 14; const LIST: u32 = 15;
#[inline] fn split(c: Cell) -> (u32, u32) { (c[0] >> 28, c[0] & 0xfff_ffff) }
/// The number of cells of a node.
#[inline] fn width(tag: u32, a: u32) -> usize {
    match tag { LAM | PI | LET | PROJ => 2, NAT | LIST => a as usize / 2 + 1, STR => (a as usize + 3) / 4 / 2 + 1, _ => 1 }
}
fn bi(k: u32) -> Bi { [Bi::Explicit, Bi::Implicit, Bi::Strict, Bi::Inst][k as usize] }
fn flat(cells: &[Cell]) -> &[u32] { unsafe { std::slice::from_raw_parts(cells.as_ptr() as *const u32, cells.len() * 2) } }
fn bytes(words: &[u32]) -> &[u8] { unsafe { std::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 4) } }
extern "C" { fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8; }
const PROT_READ: i32 = 1; const MAP_SHARED: i32 = 1;

struct Words(&'static [u32]);
impl Words {
    fn w(&mut self) -> u32 { let x = self.0[0]; self.0 = &self.0[1..]; x }
    fn n(&mut self) -> usize { self.w() as usize }
    fn list(&mut self) -> Vec<u32> { let n = self.n(); let (a, b) = self.0.split_at(n); self.0 = b; a.to_vec() }
}

impl Env {
    /// The dump, with the overrides of the dumps that TR_OV lists (paths, with : between).
    pub fn load(path: &str) -> Env {
        let mut env = Env::read(path);
        let overrides: Vec<Env> = std::env::var("TR_OV").unwrap_or_default().split(':').filter(|p| !p.is_empty()).map(Env::read).collect();
        if !overrides.is_empty() { env.add_overrides(&overrides) }
        env.declare_twins();
        env
    }
    /// Sets reach, and declares the twin c.nat and c.nat_eq : c = c.nat for the definitions c that have it and aren't unfolded in place.
    /// The terms stored here only tell which constants these use. Cx::const_type and Cx::value make the real ones.
    fn declare_twins(&mut self) {
        let ops: Set<Name> = crate::twin::OPS.iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        // The base replaces the bodies of these two, so what Lean's bodies use doesn't count.
        let replaced: Set<Name> = ["Nat.div", "Nat.modCore"].iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let mut reach = vec![false; self.names.len()];
        for m in 0..self.modules.len() {
            let mut out = vec![];
            for c in std::mem::take(&mut self.modules[m].decls) {
                out.push(c);
                let d = self.decls[c as usize].as_ref().unwrap();
                let Kind::Def(v, hint) = d.kind else { continue };
                if d.matcher || d.aux_rec || d.no_confusion || replaced.contains(&c) || self.ends_in_sort(d.ty) { continue }
                if !ops.contains(&c) && !self.names_any(v, |k| reach.get(k as usize) == Some(&true)) { continue }
                let s = self.segment(d.ty).to_vec();
                let (mut i, mut poly) = (s[0][0] as usize, !d.levels.is_empty());
                while split(s[i]).0 == PI {
                    let mut a = split(s[i]).1 as usize;
                    while split(s[a]).0 == PI { a = s[a][1] as usize }
                    poly |= split(s[a]).0 == SORT && split(s[split(s[a]).1 as usize]).0 != LZERO;
                    i = s[i][1] as usize
                }
                // A definition over types or levels gets no twin. It is unfolded in place if it is open, and else left as it is.
                if poly { reach[c as usize] = d.open_by_mark(); continue }
                reach[c as usize] = true;
                while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
                let decides = split(s[i]).0 == CONST && self.names[split(s[i]).1 as usize].starts_with("Decidable");
                // These are unfolded in place too, but a decision procedure gets a twin.
                if (d.instance || hint == Hint::Abbrev || d.proj.is_some()) && !decides && self.names[c as usize] != TWINNED_INSTANCE { continue }
                let (module, ty, red) = (d.module, d.ty, d.red);
                if [".nat", ".nat_eq"].iter().any(|s| self.ids.get(&format!("{}{s}", self.names[c as usize])).is_some_and(|&n| self.decls[n as usize].is_some())) {
                    assert!(!ops.contains(&c), "the dump declares a name that the base has for the twin of {}", self.names[c as usize]);
                    continue;
                }
                let (t, e) = (self.intern(&format!("{}.nat", self.names[c as usize])), self.intern(&format!("{}.nat_eq", self.names[c as usize])));
                let mut raw = |head: Name, args: &[Name]| {
                    let (mut s, root) = (s.clone(), s[0][0]);
                    let mut push = |cell: Cell| { s.push(cell); s.len() as u32 - 1 };
                    let no_levels = push([LIST << 28, 0]);
                    let zero = push([LZERO << 28, 0]);
                    let one = push([LSUCC << 28 | zero, 0]);
                    let one = push([LIST << 28 | 1, one]);
                    let f = push([CONST << 28 | head, one]);
                    let mut f = push([APP << 28 | f, root]);
                    for &a in args { let a = push([CONST << 28 | a, no_levels]); f = push([APP << 28 | f, a]) }
                    s[0] = [f, s.len() as u32];
                    self.more.extend(s);
                    (self.cells.len() + self.more.len() - f as usize - 1) as Raw
                };
                let (ety, ev) = (raw(eq, &[c, t]), raw(refl, &[c]));
                let blank = |name, ty, kind, red| Decl { name, module, levels: vec![], ty, kind, red, instance: false, class: false,
                    matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None };
                self.decls[t as usize] = Some(blank(t, ty, Kind::Def(v, if hint == Hint::Abbrev { Hint::Regular(1) } else { hint }), red));
                self.decls[e as usize] = Some(blank(e, ety, Kind::Thm(ev), Red::Semireducible));
                self.twin.insert(c, (t, e)); self.twinned.insert(t, c); self.twinned.insert(e, c);
                out.extend([t, e]);
            }
            self.modules[m].decls = out;
        }
        reach.resize(self.names.len(), false);
        self.reach = reach;
    }
    /// Whether the type, as written, ends in a Sort.
    fn ends_in_sort(&self, e: Raw) -> bool {
        let s = self.segment(e);
        let mut i = s[0][0] as usize;
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        split(s[i]).0 == SORT
    }
    fn intern(&mut self, s: &str) -> Name {
        if let Some(&n) = self.ids.get(s) { return n }
        self.names.push(s.into());
        self.decls.push(None);
        self.ids.insert(s.into(), self.names.len() as Name - 1);
        self.names.len() as Name - 1
    }
    /// Copies a term of another dump. map gives this dump's number for each name of the other, and levels renames level parameters.
    fn copy(&mut self, from: &Env, e: Raw, map: &[Name], levels: &[(Name, Name)]) -> Raw {
        let (s, at, mut i) = (from.segment(e), self.more.len(), 1);
        self.more.extend_from_slice(s);
        let t = &mut self.more[at..];
        while i < s.len() {
            let (tag, a) = split(s[i]);
            match tag {
                CONST => t[i][0] = tag << 28 | map[a as usize],
                LPARAM => t[i][0] = tag << 28 | levels.iter().find(|p| p.0 == a).map_or(map[a as usize], |p| p.1),
                PROJ => t[i][1] = map[s[i][1] as usize],
                LAM | PI => t[i + 1][0] = map[s[i + 1][0] as usize],
                LET => t[i + 1][1] = map[(s[i + 1][1] & 0x7fff_ffff) as usize] | s[i + 1][1] & 1 << 31,
                _ => {}
            }
            i += width(tag, a);
        }
        (self.cells.len() + at) as Raw
    }
    /// X, and each private X, gets the value of TrOv.X (with « » dropped), and a use of TrOv.X becomes a use of X.
    /// What an override uses comes before X, so a constant of a later module moves to X's module.
    fn add_overrides(&mut self, files: &[Env]) {
        let mut maps: Vec<Vec<Name>> = files.iter().map(|f| f.names.iter().map(|s| self.intern(s)).collect()).collect();
        let mut known: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        for (f, map) in files.iter().zip(&maps) { for d in f.decls.iter().flatten() { known[map[d.name as usize] as usize] = true } }
        let mut private: Map<&str, Vec<Name>> = Map::default();
        for (c, s) in self.names.iter().enumerate() {
            if let (true, true, Some(k)) = (known[c], s.starts_with("_private."), s.find(".0.")) { private.entry(&s[k + 3..]).or_default().push(c as Name) }
        }
        // (file, override, target). Only a declaration with a range is an override; one without is auxiliary.
        let mut over = vec![];
        for (k, f) in files.iter().enumerate() {
            for d in f.decls.iter().flatten() {
                let (Some(x), Some(_)) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let x = x.replace(['«', '»'], "");
                let public = self.ids.get(&x).copied().filter(|&c| known[c as usize]);
                for c in public.into_iter().chain(private.get(&*x).into_iter().flatten().copied()) { if !over.iter().any(|o: &(usize, Name, Name)| o.2 == c) { over.push((k, d.name, c)) } }
            }
        }
        let gone: Map<Name, Name> = over.iter().rev().map(|&(k, o, c)| (maps[k][o as usize], c)).collect();
        for map in &mut maps { for n in map { if let Some(&c) = gone.get(n) { *n = c } } }
        // An auxiliary declaration of TrOv.X takes a free name under X.
        let mut renamed = Set::default();
        for (f, map) in files.iter().zip(&mut maps) {
            for d in f.decls.iter().flatten() {
                let (Some(x), None) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let mut x = x.replace(['«', '»'], "");
                while self.ids.contains_key(&x) { x += "_1" }
                map[d.name as usize] = self.intern(&x);
                renamed.insert(map[d.name as usize]);
            }
        }
        let mut index: Map<String, u32> = self.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i as u32)).collect();
        for (f, map) in files.iter().zip(&maps) {
            let mut mods: Vec<u32> = vec![];
            for m in &f.modules {
                let n = self.modules.len() as u32;
                let i = *index.entry(m.name.clone()).or_insert(n);
                if i == n { self.modules.push(Module { name: m.name.clone(), decls: vec![] }) }
