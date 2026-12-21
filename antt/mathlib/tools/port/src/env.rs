// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! Lean's declarations, as the dump has them. Immutable and shared by all threads.
use crate::term::*;
use crate::util::*;
use std::sync::OnceLock;

/// An interned name. Names compare by number.
pub type Name = u32;
/// A term of the dump. Cx::import makes it a term of a thread.
pub type Raw = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Bi { Explicit, Implicit, Strict, Inst }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hint { Opaque, Abbrev, Regular(u32) }
/// Lean's reducibility attribute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Red { Reducible, InstanceReducible, ImplicitReducible, Semireducible, Irreducible }

pub struct Ind {
    pub params: usize, pub indices: usize, pub all: Vec<Name>, pub ctors: Vec<Name>,
    pub nested: usize, pub recursive: bool, pub reflexive: bool,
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
impl Rec { pub fn major(&self) -> usize { self.params + self.motives + self.minors + self.indices } }
pub enum Kind {
    Axiom, Quot,
    Thm(Raw), Opaque(Raw), Def(Raw, Hint),
    Ind(Ind),
    Ctor { ind: Name, index: usize, params: usize, fields: usize },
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
    /// For a structural recursion: the argument. wf: by well-founded recursion.
    pub structural: Option<u32>, pub wf: bool,
}
/// c x₁ … xₙ = r, where one argument may be a constructor at variables; the variables are bound in the order in which they stand.
#[derive(Clone, Copy)]
pub struct Law { pub thm: Name, pub args: usize, pub major: Option<(usize, Name)> }
pub struct Module { pub name: String, pub imports: Vec<u32>, /// each after those that it uses; an inductive block together: types, constructors, recursors
    pub decls: Vec<Name> }

#[derive(Default)]
pub struct Env {
    pub names: Vec<String>,
    pub ids: Map<String, Name>,
    /// By name; None for a name that is no constant of the dump.
    pub decls: Vec<Option<Decl>>,
    /// In import order.
    pub modules: Vec<Module>,
    cells: &'static [Cell],
    /// The terms of the joined dumps, numbered after cells.
    more: Vec<Cell>,
    /// twin.rs: what reaches the operations on ℕ; a definition's twin and the theorem between them; the way back from both.
    pub reach: Vec<bool>,
    pub twin: Map<Name, (Name, Name)>,
    pub twinned: Map<Name, Name>,
    aliases: Vec<bool>,
    /// The functions of FIELDS, each with its class and its place there.
    pub direct: Map<Name, (Name, ProjFn)>,
    /// Base's own operations on ℤ, by where antt takes Lean's step (CI in kernel.rs): a file of overrides declares TrSoft.always.X, atConstructor.X or atNumerals.X.
    /// And Int.rec, if it declares TrSoft.sealedInt.
    pub clean: Map<Name, u8>,
    pub shut_rec: Option<Name>,
    /// With TR_SEAL: the definitions that no need opens, and the casts among them.
    pub sealed: Vec<bool>,
    /// Sealed for a client alone.
    pub late: Set<Name>,
    pub casts: Set<Name>,
    pub heads: Set<Name>,
    /// The values that TR_REFOLD may have replaced.
    pub unfolded: Vec<(Name, Raw)>,
    /// The carriers among the sealed definitions, and the fields over these.
    pub bundled: Set<Name>,
    /// Open definitions that read an instance at another type, field by field.
    pub vias: Set<Name>,
    /// Written definitions that stay open by need, since only a cast of a whole type could keep them shut.
    pub loose: Set<Name>,
    /// A client's definitions that unfold everywhere (a file .open in TR_SEAL, which TR_OWN_OUT writes).
    pub own_open: Set<Name>,
    /// The laws (TrLaw.X in a file of overrides) of constants that base defines in its own way: Lean's step is a hard step along the law.
    pub laws: Map<Name, Law>,
    /// A structure that is an axiom now: the functions of its fields.
    fields: Map<Name, Vec<Name>>,
    /// For an operation that computes at numerals: its law at constructors, with their places.
    pub cases: Map<Name, Vec<(Name, Vec<(usize, Name)>)>>,
    /// A constructor that is a definition now: its law of η.
    pub views: Map<Name, Name>,
    /// The type and the value as they were before TR_SEAL.
    pub before: Map<(Name, bool), Raw>,
}
#[inline] pub fn sealed(c: Name) -> bool { env().sealed.get(c as usize).copied().unwrap_or(false) && !crate::base::all(c).iter().any(|r| r.part == "main" && r.open == "abbrev" && !env().heads.contains(&c)) }
/// Projection functions that are definitions like any other.
const HEADS: &str = "Membership.mem LE.le LT.lt Dvd.dvd HasSubset.Subset HasSSubset.SSubset DFunLike.coe SetLike.coe HasQuotient.Quotient Quiver.Hom CategoryTheory.CategoryStruct.comp CategoryTheory.CategoryStruct.id";
/// Shut like HEADS, but a definition that Lean marks reducible reads their fields directly (Cx::read_direct).
const FIELDS: &str = "Norm.norm NNNorm.nnnorm ENorm.enorm Dist.dist NNDist.nndist EDist.edist Inner.inner";
/// The one instance that gets a twin, in a client: for proofs by decide over all of its elements.
pub const TWINNED_INSTANCE: &str = "ZMod.commRing";
pub const LIBRARIES: &str = "Mathlib Init Std Lean Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient";
/// Where data that holds types stays open by need: modules, then names.
const LOOSE: &str = "Mathlib.CategoryTheory Mathlib.AlgebraicGeometry Mathlib.Algebra.Category Mathlib.Algebra.Homology Mathlib.Topology.Sheaves Mathlib.Topology.Category Mathlib.Geometry.RingedSpace Mathlib.RepresentationTheory Mathlib.AlgebraicTopology Mathlib.Condensed Mathlib.Combinatorics.Quiver Mathlib.Order.Category Mathlib.RingTheory.Extension Mathlib.Algebra.Module.Presentation Mathlib.Tactic Init.Grind Init.Omega Init.Data.Int.Linear Init.Data.Nat.Linear Init.Data.Nat.Internal Init.Data.RArray Lean Std";
const LOOSE_NAMES: &str = "Algebra.Extension Algebra.Generators Algebra.Presentation Algebra.PreSubmersive Algebra.Submersive ProfiniteGrp finGaloisGroup FiniteGaloisIntermediateField exteriorPower.presentation AbstractCompletion RelSeries OrderedFinpartition Composition Nat.beq Nat.ble Nat.mod TrBase. TrOv. _private.";
/// New casts (0), types (1), values (2) and new open definitions (3), with a table of names.
#[derive(Default)]
pub struct SealFile { names: Vec<String>, ids: Map<String, u32>, words: Vec<u32> }
impl SealFile {
    fn id(&mut self, s: String) -> u32 { let n = self.names.len() as u32; let i = *self.ids.entry(s.clone()).or_insert(n); if i == n { self.names.push(s) } i }
    pub fn add(&mut self, kind: u32, name: &str, levels: &[Name], ty: &[Cell], val: &[Cell], text: &dyn Fn(Name) -> String) {
        let n = self.id(name.into());
        self.words.extend([kind, n, levels.len() as u32]);
        for &l in levels { let l = self.id(text(l)); self.words.push(l) }
        for s in [ty, val] {
            let (mut t, mut i) = (s.to_vec(), 1);
            while i < s.len() {
                let (tag, a) = split(s[i]);
                match tag {
                    CONST | LPARAM => t[i][0] = tag << 28 | self.id(text(a)),
                    PROJ => t[i][1] = self.id(text(s[i][1])),
                    LAM | PI => t[i + 1][0] = self.id(text(s[i + 1][0])),
                    LET => t[i + 1][1] = self.id(text(s[i + 1][1] & 0x7fff_ffff)) | s[i + 1][1] & 1 << 31,
                    _ => {}
                }
                i += width(tag, a);
            }
            self.words.push(t.len() as u32);
            self.words.extend(flat(&t));
        }
    }
    pub fn write(&self, path: &str) {
        let text = self.names.join("\n");
        let mut o = (text.len() as u64).to_le_bytes().to_vec();
        o.extend(text.bytes());
        o.extend(bytes(&self.words));
        std::fs::write(path, o).unwrap()
    }
}
pub static ENV: OnceLock<Env> = OnceLock::new();
pub fn env() -> &'static Env { ENV.get().unwrap() }
pub fn decl(c: Name) -> &'static Decl { env().decls[c as usize].as_ref().unwrap_or_else(|| crate::fail!("missing", "{}", show(c))) }
pub fn find(s: &str) -> Option<Name> { env().ids.get(s).copied().filter(|&c| env().decls[c as usize].is_some()) }
pub fn named(s: &str) -> Name { find(s).unwrap_or_else(|| crate::fail!("missing", "{s}")) }
pub fn show(c: Name) -> &'static str { &env().names[c as usize] }

// The dump (../translate/lean/dump.c) is cells of two u32. The header has four u64: a magic number and the cells where the declarations, their order
// and the names start. A Raw is the first cell of a term's own segment: (root, number of cells), then its nodes and levels, each after
// its parts, which it names by their cell in the segment. A node's first word has its tag in the top four bits.
pub type Cell = [u32; 2];
const APP: u32 = 0; const VAR: u32 = 1; const CONST: u32 = 2; const SORT: u32 = 3; const LAM: u32 = 4; const PI: u32 = 5; const LET: u32 = 6;
const PROJ: u32 = 7; const NAT: u32 = 8; const STR: u32 = 9; const LZERO: u32 = 10; const LSUCC: u32 = 11; const LMAX: u32 = 12;
const LIMAX: u32 = 13; const LPARAM: u32 = 14; const LIST: u32 = 15;
#[inline] fn split(c: Cell) -> (u32, u32) { (c[0] >> 28, c[0] & 0xfff_ffff) }
#[inline] fn width(tag: u32, a: u32) -> usize {
    match tag { LAM | PI | LET | PROJ => 2, NAT | LIST => a as usize / 2 + 1, STR => (a as usize + 3) / 4 / 2 + 1, _ => 1 }
}
fn bi(k: u32) -> Bi { [Bi::Explicit, Bi::Implicit, Bi::Strict, Bi::Inst][k as usize] }
fn flat(cells: &[Cell]) -> &[u32] { unsafe { std::slice::from_raw_parts(cells.as_ptr() as *const u32, cells.len() * 2) } }
fn bytes(words: &[u32]) -> &[u8] { unsafe { std::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 4) } }
extern "C" { fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8; }

struct Words(&'static [u32]);
impl Words {
    fn w(&mut self) -> u32 { let x = self.0[0]; self.0 = &self.0[1..]; x }
    fn n(&mut self) -> usize { self.w() as usize }
    fn list(&mut self) -> Vec<u32> { let n = self.n(); let (a, b) = self.0.split_at(n); self.0 = b; a.to_vec() }
}

impl Env {
    /// The dump, joined with the overrides that TR_OV lists (paths, with : between).
    pub fn load(path: &str) -> Env {
        let list = std::env::var("TR_OV").unwrap_or_default();
        let mut env = Env::load_with(path, &list.split(':').filter(|p| !p.is_empty()).collect::<Vec<_>>());
        for p in std::env::var("TR_EXT").unwrap_or_default().split(':').filter(|p| !p.is_empty()) { env.extend(Env::read(p)) }
        if let Ok(p) = std::env::var("TR_MADE") { env.adopt(Env::read(&p)) }
        if list.split(':').filter(|p| !p.is_empty()).count() > 1 { env.settle() }
        env.clean = env.names.iter().filter_map(|s| { let (k, x) = s.strip_prefix("TrSoft.")?.split_once('.')?; Some((*env.ids.get(x)?, 1 + ["always", "atConstructor", "atNumerals"].iter().position(|&w| w == k)? as u8)) })
            .filter(|x| env.decls[x.0 as usize].is_some()).collect();
        if env.ids.contains_key("TrSoft.sealedInt") { env.shut_rec = env.ids.get("Int.rec").copied() }
        if std::env::var_os("TR_SEAL").is_some() { env.unwrap(); if let Ok(p) = std::env::var("TR_REFOLD") { env.refold(&p) } }
        env.decided();
        env.twins();
        if let Ok(s) = std::env::var("TR_SEAL") { env.seal(&s.split(':').filter(|p| !p.is_empty()).collect::<Vec<_>>()); env.find_aliases() }
        env
    }
    /// The operations of a copied instance and its laws as projections of the first one (TR_REFOLD: the dump of base/refold/TrAux.lean), where the dump has all that they name.
    fn refold(&mut self, path: &str) {
        let f = Env::read(path);
        let map: Vec<Name> = f.names.iter().map(|s| self.intern(s)).collect();
        for d in f.decls.iter().flatten() {
            let (Some(&c), Kind::Def(v, _) | Kind::Thm(v)) = (f.names[d.name as usize].strip_prefix("TrOv.").and_then(|x| self.ids.get(x)), &d.kind) else { continue };
            let Some(x) = self.decls[c as usize].as_ref() else { continue };
            if self.names[c as usize].rsplit_once('.').is_some_and(|p| include_str!("../base/refold/SKIP.txt").lines().any(|l| l == p.0)) { continue }
            if let Kind::Def(w, _) = x.kind { self.unfolded.push((c, w)) }
            let x = self.decls[c as usize].as_ref().unwrap();
            if f.constants(*v).iter().any(|&k| self.decls[map[k as usize] as usize].is_none()) { continue }
            let levels: Vec<_> = d.levels.iter().copied().zip(x.levels.iter().copied()).collect();
            let v = self.copy(&f, *v, &map, &levels);
            if let Kind::Def(w, _) | Kind::Thm(w) = &mut self.decls[c as usize].as_mut().unwrap().kind { *w = v }
        }
    }
    /// Where Lean had unfolded Classical.propDecidable to its choice, the override stands again.
    fn decided(&mut self) {
        let [Some(&dec), Some(&ty), Some(&choice)] = ["Classical.propDecidable", "Decidable", "Classical.choice"].map(|s| self.ids.get(s)) else { return };
        let Some(Kind::Def(v, _)) = self.decls[dec as usize].as_ref().map(|d| &d.kind) else { return };
        if self.names_any(*v, |k| k == choice) { return }
        let fold = |env: &mut Env, e: Raw| {
            if !env.names_any(e, |k| k == choice) { return e }
            let (s, mut i, mut hits) = (env.segment(e), 1, vec![]);
            let call = |k: u32, c: Name| { let (tag, f) = split(s[k as usize]); tag == APP && s[f as usize][0] == CONST << 28 | c };
            while i < s.len() {
                let (tag, a) = split(s[i]);
                if tag == APP && call(a, choice) && call(s[a as usize][1], ty) { hits.push((i, a as usize, s[s[a as usize][1] as usize])) }
                i += width(tag, a);
            }
            if hits.is_empty() { return e }
            // the cell of the choice at its type takes the constant
            let mut t = s.to_vec();
            for (i, f, d) in hits { (t[i][1], t[f]) = (d[1], [CONST << 28 | dec, s[split(d).1 as usize][1]]) }
            env.more.extend(t.iter());
            (env.cells.len() + env.more.len() - t.len()) as Raw
        };
        for c in 0..self.decls.len() {
            let Some(d) = &self.decls[c] else { continue };
            let (ty, value) = (d.ty, if let Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) = d.kind { Some(v) } else { None });
            let (ty, value) = (fold(self, ty), value.map(|v| fold(self, v)));
            let d = self.decls[c].as_mut().unwrap();
            d.ty = ty;
            if let (Some(v), Kind::Thm(w) | Kind::Def(w, _) | Kind::Opaque(w)) = (value, &mut d.kind) { *w = v }
        }
        for k in 0..self.unfolded.len() { self.unfolded[k].1 = fold(self, self.unfolded[k].1) }
    }
    /// An irreducible_def becomes a plain definition, and its equation holds by refl.
    fn unwrap(&mut self) {
        let inner: Map<Name, Name> = self.names.iter().enumerate().filter_map(|(w, s)| {
            s.find("wrapped._@.")?;
            Some((w as Name, self.constants(self.decls[w].as_ref()?.ty).into_iter().find(|&k| self.names[k as usize].contains("definition._@."))?))
        }).collect();
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let same: Vec<Name> = (0..self.names.len() as Name).collect();
        for c in 0..self.decls.len() {
            let Some(d) = &self.decls[c] else { continue };
            let (Kind::Def(v, _) | Kind::Thm(v)) = d.kind else { continue };
            if !self.names_any(v, |k| inner.contains_key(&k)) || self.names_any(d.ty, |k| inner.contains_key(&k)) { continue }
            let new = if let Kind::Thm(_) = d.kind {
                let mut s = self.segment(d.ty).to_vec();
                let (mut i, mut pis) = (s[0][0] as usize, vec![]);
                while split(s[i]).0 == PI { pis.push(i); i = s[i][1] as usize }
                let mut xs = vec![];
                while split(s[i]).0 == APP { xs.push(s[i][1]); i = split(s[i]).1 as usize }
                if split(s[i]) != (CONST, eq) || xs.len() != 3 { continue }
                s.push([CONST << 28 | refl, s[i][1]]);
                for x in [xs[2], xs[1]] { s.push([APP << 28 | s.len() as u32 - 1, x]) }
                let mut r = s.len() as u32 - 1;
                for &p in pis.iter().rev() { let at = s.len() as u32; s.extend([[LAM << 28 | split(s[p]).1, r], s[p + 1]]); r = at }
                s[0] = [r, s.len() as u32];
                let at = self.cells.len() + self.more.len();
                self.more.extend(s);
                at as Raw
            } else {
                let (s, mut i) = (self.segment(v), 1);
                while !(split(s[i]).0 == CONST && inner.contains_key(&split(s[i]).1)) { i += width(split(s[i]).0, split(s[i]).1) }
                let params = |s: &[Cell], i: usize| -> Vec<Name> { let at = s[i][1] as usize; flat(&s[at..])[1..=split(s[at]).1 as usize].iter().map(|&k| split(s[k as usize]).1).collect() };
                let (wrapped, from) = (self.decls[split(s[i]).1 as usize].as_ref().unwrap(), self.decls[inner[&split(s[i]).1] as usize].as_ref().unwrap());
                let (t, mut j) = (self.segment(wrapped.ty), 1);
                while split(t[j]) != (CONST, from.name) { j += width(split(t[j]).0, split(t[j]).1) }
                let given = params(s, i);
                let levels: Vec<(Name, Name)> = from.levels.iter().zip(params(t, j)).map(|(&u, p)| (u, given[wrapped.levels.iter().position(|&q| q == p).unwrap()])).collect();
                let Kind::Def(w, _) = from.kind else { continue };
                let cells = self.segment(w).to_vec();
                self.copy(&Env { more: cells, ..Env::default() }, 0, &same, &levels)
            };
            match &mut self.decls[c].as_mut().unwrap().kind { Kind::Def(v, _) | Kind::Thm(v) => *v = new, _ => {} }
        }
    }
    /// Declares c.nat and c.nat_eq : c = c.nat. The kernel makes the twin's value, and the level of the equation.
    fn twins(&mut self) {
        let ops: Set<Name> = crate::twin::OPS.iter().filter_map(|s| self.ids.get(*s).copied()).collect();
        let stop: Set<Name> = ["Nat.div", "Nat.modCore"].iter().filter_map(|s| self.ids.get(*s).copied()).chain(self.clean.keys().copied()).collect();
        let (Some(&eq), Some(&refl)) = (self.ids.get("Eq"), self.ids.get("Eq.refl")) else { return };
        let mut reach = vec![false; self.names.len()];
        for m in 0..self.modules.len() {
            let mut out = vec![];
            for c in std::mem::take(&mut self.modules[m].decls) {
                out.push(c);
                let d = self.decls[c as usize].as_ref().unwrap();
                let Kind::Def(v, hint) = d.kind else { continue };
                if d.matcher || d.aux_rec || d.no_confusion || stop.contains(&c) || self.former(d.ty).is_some() { continue }
                if !ops.contains(&c) && !self.names_any(v, |k| reach.get(k as usize) == Some(&true)) { continue }
                let s = self.segment(d.ty).to_vec();
                let (mut i, mut poly) = (s[0][0] as usize, !d.levels.is_empty());
                while split(s[i]).0 == PI {
                    let mut a = split(s[i]).1 as usize;
                    while split(s[a]).0 == PI { a = s[a][1] as usize }
                    poly |= split(s[a]).0 == SORT && split(s[split(s[a]).1 as usize]).0 != LZERO;
                    i = s[i][1] as usize
                }
                // over types: unfolded in place if it is open, else left
                if poly { reach[c as usize] = marked(d); continue }
                reach[c as usize] = true;
                while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
                let decides = split(s[i]).0 == CONST && self.names[split(s[i]).1 as usize].starts_with("Decidable");
                // a library's recursion may be by clauses, which don't convert with Lean's value
                let recursion = crate::table::on() && d.structural.is_some();
                let twinned = crate::table::on() && self.names[c as usize] == TWINNED_INSTANCE;
                if (d.instance || hint == Hint::Abbrev || d.proj.is_some()) && !decides && !recursion && !twinned { continue }
                let (module, levels, ty, red) = (d.module, d.levels.clone(), d.ty, d.red);
                let (t, e) = (self.intern(&format!("{}.nat", self.names[c as usize])), self.intern(&format!("{}.nat_eq", self.names[c as usize])));
                let mut raw = |head: Name, args: &[Name]| {
                    let mut s = s.clone();
                    let mut push = |cell: Cell| { s.push(cell); s.len() as u32 - 1 };
                    let ps: Vec<u32> = levels.iter().map(|&u| push([LPARAM << 28 | u, 0])).collect();
                    let words: Vec<u32> = std::iter::once(LIST << 28 | ps.len() as u32).chain(ps).chain([0]).collect();
                    let own = words.chunks_exact(2).map(|w| push([w[0], w[1]])).min().unwrap();
                    let zero = push([LZERO << 28, 0]);
                    let one = push([LSUCC << 28 | zero, 0]);
                    let one = push([LIST << 28 | 1, one]);
                    let f = push([CONST << 28 | head, one]);
                    let mut f = push([APP << 28 | f, u32::MAX]);
                    let at = f as usize;
                    for &a in args { let a = push([CONST << 28 | a, own]); f = push([APP << 28 | f, a]) }
                    s[at][1] = s[0][0];
                    s[0] = [f, s.len() as u32];
                    self.more.extend(s);
                    (self.cells.len() + self.more.len() - f as usize - 1) as Raw
                };
                let (ety, ev) = (raw(eq, &[c, t]), raw(refl, &[c]));
                let blank = |name, ty, kind, red| Decl { name, module, levels: levels.clone(), ty, kind, red, instance: false, class: false,
                    matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None, structural: None, wf: false };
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
    /// Joins the constructors that fill defaults (TR_MADE: the dump of lean/TrDefaults.lean) of the structures at hand, each with its proofs last in the latest module that it needs.
    fn adopt(&mut self, mut f: Env) {
        let owner = |s: &str| s.split_once(".ofDefaults").or(s.split_once(".along")).or(s.rsplit_once(".gcongr")).map(|x| x.0.to_string());
        let part = |s: &str| format!("{}{}", owner(s).unwrap_or_default(), s.contains(".along"));
        for m in f.modules.iter_mut().filter(|m| m.name == "TrDefaults") { m.decls.retain(|&c| owner(&f.names[c as usize]).and_then(|s| self.ids.get(&s)).is_some_and(|&s| self.decls[s as usize].is_some())) }
        self.extend(f);
        let Some(from) = self.modules.iter().position(|m| m.name == "TrDefaults") else { return };
        let (all, mut home): (Vec<Name>, Map<String, u32>) = (std::mem::take(&mut self.modules[from].decls), Map::default());
        for &c in &all {
            let d = self.decls[c as usize].as_ref().unwrap();
            let (Kind::Thm(v) | Kind::Def(v, _)) = d.kind else { continue };
            let last = self.constants(d.ty).into_iter().chain(self.constants(v)).map(|k| self.decls[k as usize].as_ref().unwrap().module).filter(|&m| m != from as u32).max().unwrap_or(0);
            let h = home.entry(part(&self.names[c as usize])).or_default();
            *h = last.max(*h)
        }
        for c in all {
            let (s, d) = (part(&self.names[c as usize]), self.decls[c as usize].as_mut().unwrap());
            d.module = home[&s];
            if [".ofDefaults", ".along", ".gcongr", ".gcongr'"].iter().any(|x| self.names[c as usize].ends_with(x)) { d.range = Some((0, 0)) }
            self.modules[home[&s] as usize].decls.push(c)
        }
    }
    /// Joins a dump of further modules (TR_EXT): what is new comes last in its module.
    fn extend(&mut self, f: Env) {
        let had: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        let complex = self.ids.get("Complex.instInv").is_some_and(|&c| self.decls[c as usize].as_ref().is_some_and(|d| self.modules[d.module as usize].decls.contains(&c)));
        self.join(std::slice::from_ref(&f));
        for n in ["Int.add", "Int.mul", "Int.neg", "Int.sub", "Int.pow"] { if let Some(d) = self.ids.get(n).and_then(|&c| self.decls[c as usize].as_mut()) { d.red = Red::Semireducible } }
        let plain = |c: Name| { let s = &f.names[c as usize][..]; s.strip_prefix("TrLaw.").unwrap_or(s) };
        let mut listed = vec![false; self.names.len()];
        for m in &self.modules { for &c in &m.decls { listed[c as usize] = true } }
        let mut todo: Vec<Name> = f.modules.iter().filter(|m| m.name.starts_with("Link") || m.name.starts_with("Tr") && (complex || m.name != "TrComplex")).flat_map(|m| &m.decls).map(|&c| self.ids[plain(c)]).collect();
        let mut wanted = vec![false; self.names.len()];
        while let Some(c) = todo.pop() {
            let Some(d) = self.decls[c as usize].as_ref().filter(|_| !listed[c as usize] && !wanted[c as usize]) else { continue };
            wanted[c as usize] = true;
            todo.extend(self.block(c)); todo.extend(self.constants(d.ty));
            match &d.kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => todo.extend(self.constants(*v)), Kind::Rec(r) => for u in &r.rules { todo.extend(self.constants(u.rhs)) }, _ => {} }
        }
        for c in f.modules.iter().flat_map(|m| &m.decls) {
            let c = self.ids[plain(*c)];
            if !wanted[c as usize] { continue }
            let Some(d) = self.decls[c as usize].as_ref().filter(|_| !self.names[c as usize].starts_with("TrOv.")) else { continue };
            if !std::mem::replace(&mut listed[c as usize], true) {
                // a new constant with an override takes along what the override names
                let (m, uses) = (d.module, if let Kind::Def(v, _) = d.kind { self.constants(v) } else { vec![] });
                for k in uses {
                    let from = self.decls[k as usize].as_ref().unwrap().module;
                    if self.modules[m as usize].name.starts_with("Tr") || !self.modules[from as usize].name.starts_with("Tr") { continue }
                    self.decls[k as usize].as_mut().unwrap().module = m;
                    self.modules[from as usize].decls.retain(|&x| x != k);
                    listed[k as usize] = true;
                    self.modules[m as usize].decls.push(k)
                }
                self.modules[m as usize].decls.push(c)
            }
        }
        for c in 0..self.decls.len() { if !listed[c] && !had.get(c).is_some_and(|&h| h) { self.decls[c] = None } }
    }
    /// The written type ends in a Sort: Some(true) if that is not Prop.
    pub fn former(&self, e: Raw) -> Option<bool> {
        let s = self.segment(e);
        let mut i = s[0][0] as usize;
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        (split(s[i]).0 == SORT).then(|| split(s[split(s[i]).1 as usize]).0 != LZERO)
    }
    pub fn cells(&self, e: Raw) -> &[Cell] { self.segment(e) }
    /// The constant at the head of a type, behind its arrows.
    pub fn result_head(&self, e: Raw) -> Option<Name> {
        let s = self.segment(e);
        let mut i = s[0][0] as usize;
        while split(s[i]).0 == PI { i = s[i][1] as usize }
        while split(s[i]).0 == APP { i = split(s[i]).1 as usize }
        (split(s[i]).0 == CONST).then(|| split(s[i]).1)
    }
    /// Types of the loose modules and names that are shut all the same, since they have instances of their own: those of base/SYNONYMS.txt,
    /// or, with TR_LIST=synonyms, each that has one, which is printed.
    fn synonyms(&self) -> Set<Name> {
        if std::env::var("TR_LIST").as_deref() != Ok("synonyms") { return include_str!("../base/SYNONYMS.txt").lines().filter_map(|s| self.ids.get(s).copied()).collect() }
        let mut r = Set::default();
        for d in self.decls.iter().flatten().filter(|d| d.instance) {
            let s = self.segment(d.ty);
            let mut i = s[0][0] as usize;
            while split(s[i]).0 == PI { i = s[i][1] as usize }
            while split(s[i]).0 == APP {
                let mut x = s[i][1] as usize;
                while split(s[x]).0 == APP { x = split(s[x]).1 as usize }
                if split(s[x]).0 == CONST { r.insert(split(s[x]).1); }
                i = split(s[i]).1 as usize
            }
        }
        r.retain(|&c| self.decls[c as usize].as_ref().is_some_and(|d| matches!(d.kind, Kind::Def(..)) && !marked(d) && d.range.is_some() && self.former(d.ty) == Some(true) && !self.loose.contains(&c) && !self.clean.contains_key(&c)
            && self.modules[d.module as usize].name.starts_with("Mathlib") && !self.modules[d.module as usize].name.starts_with("Mathlib.Tactic")
            && (LOOSE_NAMES.split(' ').any(|p| self.names[c as usize].starts_with(p)) || LOOSE.split(' ').any(|p| self.modules[d.module as usize].name.starts_with(p)))));
        for &c in &r { println!("synonym {}", self.names[c as usize]) }
        r
    }
    /// The first field of a structure, if it is a type, a field is an instance, and the structure has a category. The libraries' stand in base/CARRIERS.txt
    /// (TR_LIST=carriers prints them), so that they don't depend on what the dump holds. Outside the libraries any field, and no category is asked for.
    fn carriers(&self) -> String {
        let list = std::env::var("TR_LIST").as_deref() == Ok("carriers");
        let cats: Vec<Name> = ["Category", "LargeCategory", "SmallCategory"].iter().filter_map(|s| self.ids.get(&format!("CategoryTheory.{s}")).copied()).collect();
        let mut has: Set<Name> = Set::default();
        for d in self.decls.iter().flatten().filter(|d| d.instance) {
            let s = self.segment(d.ty);
            let mut i = s[0][0] as usize;
            while split(s[i]).0 == PI { i = s[i][1] as usize }
            if split(s[i]).0 != APP { continue }
            let (f, mut x) = (split(s[i]).1 as usize, s[i][1] as usize);
            while split(s[x]).0 == APP { x = split(s[x]).1 as usize }
            if split(s[f]).0 == CONST && cats.contains(&split(s[f]).1) && split(s[x]).0 == CONST { has.insert(split(s[x]).1); }
        }
        let mut r: Vec<&str> = include_str!("../base/CARRIERS.txt").lines().collect();
        for d in self.decls.iter().flatten() {
            let library = LIBRARIES.split(' ').any(|l| self.modules[d.module as usize].name.split('.').next() == Some(l));
            let any = !list && !library;
            let Some(p) = d.proj.filter(|p| (p.index == 0 || any) && !p.class) else { continue };
            let Some(Decl { kind: Kind::Ctor { ind, .. }, .. }) = &self.decls[p.ctor as usize] else { continue };
            if !has.contains(ind) && !any || self.former(d.ty) != Some(true) || self.binders(d.ty).len() != p.params + 1 { continue }
            if !self.modules[d.module as usize].decls.iter().any(|&k| self.decls[k as usize].as_ref().is_some_and(|e| e.instance && e.proj.is_some_and(|q| q.ctor == p.ctor) && self.names_any(e.ty, |k| k == d.name))) && !list { continue }
            if library && list { println!("carrier {}", self.names[d.name as usize]) }
            if !library { r.push(&self.names[d.name as usize]) }
        }
        r.join(" ")
    }
    fn seal(&mut self, files: &[&str]) {
        let _ = SHUT.set(include_str!("../base/SHUT.txt").lines().filter_map(|s| self.ids.get(s).copied()).collect());
        let carriers = self.carriers();
        // the fields over a carrier are definitions, at the types that Lean writes for them
        for h in carriers.split(' ') {
            let Some((c, p)) = self.ids.get(h).and_then(|&c| Some((c, self.decls[c as usize].as_ref()?.proj?))) else { continue };
            let over: Vec<Name> = self.decls.iter().flatten().filter(|d| d.proj.is_some_and(|q| q.ctor == p.ctor) && self.names_any(d.ty, |k| k == c)).map(|d| d.name).collect();
            for k in over { let d = self.decls[k as usize].as_mut().unwrap(); (d.proj, d.red) = (None, Red::Reducible); self.bundled.insert(k); }
            self.bundled.insert(c);
        }
        for h in FIELDS.split(' ') {
            let Some((c, p)) = self.ids.get(h).and_then(|&c| Some((c, self.decls[c as usize].as_ref()?.proj?))) else { continue };
            if let Some(Decl { kind: Kind::Ctor { ind, .. }, .. }) = self.decls[p.ctor as usize] { self.direct.insert(c, (ind, p)); }
        }
        for h in HEADS.split(' ').chain(FIELDS.split(' ')).chain(carriers.split(' ')) {
            let Some(d) = self.ids.get(h).and_then(|&c| self.decls[c as usize].as_mut()) else { continue };
            if let Kind::Def(_, k) = &mut d.kind { *k = Hint::Regular(0) }
            (d.proj, d.red, d.instance) = (None, Red::Semireducible, false);
            self.heads.insert(d.name);
        }
        let blank = |name, module, levels, ty, v| Decl { name, module, levels, ty, kind: Kind::Def(v, Hint::Regular(100_000)), red: Red::Semireducible, instance: false, class: false,
            matcher: false, aux_rec: false, no_confusion: false, proj: None, range: None, structural: None, wf: false };
        let open = |name, module, levels, ty, v| Decl { kind: Kind::Def(v, Hint::Abbrev), red: Red::Reducible, ..blank(name, module, levels, ty, v) };
        let mut loose = include_str!("../base/LOOSE.txt").to_string();
        for f in files {
            let b = std::fs::read(f).unwrap_or_else(|e| panic!("{f}: {e}"));
            if f.ends_with(".open") { self.own_open.extend(std::str::from_utf8(&b).unwrap().lines().filter_map(|s| self.ids.get(s).copied())) }
            if f.ends_with(".loose") || f.ends_with(".open") { loose += std::str::from_utf8(&b).unwrap(); continue }
            let n = u64::from_le_bytes(b[..8].try_into().unwrap()) as usize;
            let map: Vec<Name> = std::str::from_utf8(&b[8..8 + n]).unwrap().split('\n').map(|s| self.intern(s)).collect();
            let w: Vec<u32> = b[8 + n..].chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
            let (mut i, mut new) = (0, vec![]);
            while i < w.len() {
                let (kind, c, k) = (w[i], map[w[i + 1] as usize], w[i + 2] as usize);
                let levels: Vec<Name> = w[i + 3..i + 3 + k].iter().map(|&l| map[l as usize]).collect();
                i += 3 + k;
                let mut raw = [0; 2];
                for r in &mut raw {
                    let cells: Vec<Cell> = w[i + 1..i + 1 + 2 * w[i] as usize].chunks(2).map(|c| [c[0], c[1]]).collect();
                    i += 1 + cells.len() * 2;
                    if !cells.is_empty() { *r = self.copy(&Env { more: cells, ..Env::default() }, 0, &map, &[]) }
                }
                if kind == 0 { self.decls[c as usize] = Some(blank(c, u32::MAX, levels, raw[0], raw[1])); self.casts.insert(c); new.push(c); continue }
                if kind == 3 { self.decls[c as usize] = Some(open(c, u32::MAX, levels, raw[0], raw[1])); self.vias.insert(c); new.push(c); continue }
                let Some(d) = self.decls[c as usize].as_mut() else { continue };
                if kind == 1 { self.before.entry((c, false)).or_insert(d.ty); d.ty = raw[0] } else if let Kind::Def(v, _) = &mut d.kind { self.before.entry((c, true)).or_insert(*v); *v = raw[1] }
            }
            // a cast stands in the last module that its type or value names
            while !new.is_empty() {
                new.retain(|&c| {
                    let d = self.decls[c as usize].as_ref().unwrap();
                    let mut us = self.constants(d.ty);
                    if let Kind::Def(v, _) = d.kind { us.extend(self.constants(v)) }
                    if us.iter().any(|&u| self.decls[u as usize].is_none()) { self.decls[c as usize] = None; self.casts.remove(&c); self.vias.remove(&c); return false }
                    let m = us.iter().map(|&u| self.decls[u as usize].as_ref().unwrap().module).max().unwrap_or(0);
                    if m == u32::MAX { return true }
                    self.decls[c as usize].as_mut().unwrap().module = m;
                    self.modules[m as usize].decls.push(c);
                    false
                });
            }
        }
        if std::env::args().nth(1).as_deref() == Some("seal") {
            let any = self.decls[self.ids["id"] as usize].as_ref().unwrap().ty;
            for k in 0..40_000 { let c = self.intern(&format!("TrSeal.new_{k}")); self.decls[c as usize] = Some(blank(c, 0, vec![], any, any)); self.casts.insert(c); }
            for k in 0..40_000 { let c = self.intern(&format!("TrSeal.open_{k}")); self.decls[c as usize] = Some(open(c, 0, vec![], any, any)); }
            for k in 1..40 { self.intern(&format!("u_{k}")); }
        }
        self.loose = loose.lines().filter_map(|s| self.ids.get(s).copied()).collect();
        let synonyms = self.synonyms();
        self.sealed = self.decls.iter().map(|d| d.as_ref().is_some_and(|d| {
            if self.casts.contains(&d.name) || self.shut_rec == Some(d.name) || synonyms.contains(&d.name) || shut(d.name) { return true }
            if self.clean.contains_key(&d.name) { return false }
            if self.loose.contains(&d.name) { return false }
            let (s, m) = (&self.names[d.name as usize], &self.modules[d.module as usize].name);
            matches!(d.kind, Kind::Def(..)) && !marked(d) && d.range.is_some() && !s.rsplit('.').next().unwrap().starts_with('_')
                && !LOOSE_NAMES.split(' ').any(|p| s.starts_with(p)) && (self.heads.contains(&d.name) || !LOOSE.split(' ').any(|p| m.starts_with(p)) || m.starts_with("Mathlib") && !m.starts_with("Mathlib.Tactic") && self.former(d.ty) == Some(false))
        })).collect();
        // for a client, all that the library keeps shut
        for (s, open) in crate::table::constants() {
            let Some(d) = self.ids.get(s).and_then(|&c| self.decls[c as usize].as_ref()) else { continue };
            if !open && matches!(d.kind, Kind::Def(..)) && !marked(d) && !self.sealed[d.name as usize] && !self.clean.contains_key(&d.name) { self.sealed[d.name as usize] = true; self.late.insert(d.name); }
        }
    }
    /// The dump, joined with dumps of overrides (base/TrOv.lean): X, and each private X, has the value of TrOv.X (« » dropped), and a use of TrOv.X is a use of X.
    /// What an override uses comes before X: a constant of a later module moves to X's module. An axiom in place of a type shuts it.
    pub fn load_with(path: &str, overrides: &[&str]) -> Env {
        let mut env = Env::read(path);
        if !overrides.is_empty() { env.join(&overrides.iter().map(|p| Env::read(p)).collect::<Vec<_>>()) }
        env
    }
    fn intern(&mut self, s: &str) -> Name {
        if let Some(&n) = self.ids.get(s) { return n }
        self.names.push(s.into());
        self.decls.push(None);
        self.ids.insert(s.into(), self.names.len() as Name - 1);
        self.names.len() as Name - 1
    }
    /// Copies a term of another dump; levels renames level parameters.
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
    fn join(&mut self, files: &[Env]) {
        let mut maps: Vec<Vec<Name>> = files.iter().map(|f| f.names.iter().map(|s| self.intern(s)).collect()).collect();
        let mut known: Vec<bool> = self.decls.iter().map(|d| d.is_some()).collect();
        for (f, map) in files.iter().zip(&maps) { for d in f.decls.iter().flatten() { known[map[d.name as usize] as usize] = true } }
        let mut private: Map<&str, Vec<Name>> = Map::default();
        for (c, s) in self.names.iter().enumerate() {
            if let (true, true, Some(k)) = (known[c], s.starts_with("_private."), s.find(".0.")) { private.entry(&s[k + 3..]).or_default().push(c as Name) }
        }
        // (file, override, target); an auxiliary declaration has no range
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
        // an auxiliary declaration of TrOv.X takes a free name under X
        let mut named = Set::default();
        for (f, map) in files.iter().zip(&mut maps) {
            for d in f.decls.iter().flatten() {
                let (Some(x), None) = (f.names[d.name as usize].strip_prefix("TrOv."), d.range) else { continue };
                let mut x = x.replace(['«', '»'], "");
                while self.ids.contains_key(&x) { x += "_1" }
                map[d.name as usize] = self.intern(&x);
                named.insert(map[d.name as usize]);
            }
        }
        let mut laws = vec![];
        for (f, map) in files.iter().zip(&mut maps) {
            for d in f.decls.iter().flatten() {
                let Some(x) = f.names[d.name as usize].strip_prefix("TrLaw.") else { continue };
                assert!(!self.ids.contains_key(x), "{x}: the name of a law is taken");
                map[d.name as usize] = self.intern(x);
                named.insert(map[d.name as usize]);
                if d.range.is_some() { laws.push(map[d.name as usize]) }
            }
        }
        let mut index: Map<String, u32> = self.modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i as u32)).collect();
        // the modules of overrides come last
        for last in [false, true] {
            for f in files {
                for m in f.modules.iter().filter(|m| m.name.starts_with("TrOv") == last) {
                    if index.contains_key(&m.name) { continue }
                    index.insert(m.name.clone(), self.modules.len() as u32);
                    self.modules.push(Module { name: m.name.clone(), imports: m.imports.iter().map(|&j| index[&f.modules[j as usize].name]).collect(), decls: vec![] })
                }
            }
        }
        for (f, map) in files.iter().zip(&maps) {
            let mods: Vec<u32> = f.modules.iter().map(|m| index[&m.name]).collect();
            let at = |n: Name| map[n as usize];
            let all = |ns: &[Name]| ns.iter().map(|&n| at(n)).collect::<Vec<_>>();
            for d in f.decls.iter().flatten() {
                if self.decls[at(d.name) as usize].is_some() || self.names[at(d.name) as usize] != f.names[d.name as usize] && !named.contains(&at(d.name)) { continue }
                let mut cp = |e: Raw| self.copy(f, e, map, &[]);
                let kind = match &d.kind {
