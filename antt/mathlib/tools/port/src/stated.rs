// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that the lets of an exact text state. antt would write out the type that it infers, with little shared, and compare it anew at each use.
//! So a shared term states the type at which it is most often used, and that type shares its parts with the text.
use crate::kernel::T;
use crate::level::ItemId;
use crate::out::*;
use crate::sig::*;
use crate::term::*;
use crate::tr::*;
use crate::util::*;
use std::rc::Rc;
use std::sync::Arc;

/// The type of a translated term, by a term of Lean's: this type, this term's type, Coded of this type, the proposition in this shape, or this type's universe (which no let states).
#[derive(Clone, Copy, PartialEq)]
pub enum Has { Type(E), TypeOf(E), Code(E), Form(Sh, E), Universe(E), /** the rest of the type of a constant that is partly applied, which no let states */ Rest(E), /** the same, which a let states: an index into Types::calls */ After(u32) }
/// For each term, the types at which it was checked, each with its trace and the number of such checks.
#[derive(Default)]
pub struct Types(Map<A, Vec<(Has, T, u32)>>, /** the parts of items that types have named */ Map<String, (ItemId, &'static str)>,
    /** a constant's signature, what is left of its type, and its first arguments */ Vec<(Arc<Sig>, E, Vec<E>)>,
    /** the type that follows from the term alone, with the term's whole trace */ Map<A, (Has, T)>, /** the free variables */ Map<A, Rc<[V]>>,
    /** the item's lemmas, and those of them that don't stand before the slot in hand */ pub Set<String>, Set<String>);
/// The items that have a text. A stated type names no other.
pub static KNOWN: std::sync::RwLock<Option<Set<ItemId>>> = std::sync::RwLock::new(None);
/// In a text that is exact throughout (TR_EXACT).
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| !crate::table::held() && std::env::var_os("TR_EXACT").is_some()); *ON }
/// The names that may unfold where the text stands, and the levels in scope.
struct Scope<'a> { line: Vec<String>, levels: &'a [String], vars: &'a [V], body: bool }

/// A let is left out if its type has more nodes than this many times those that it saves.
const GAIN: f64 = 2.0;
/// The most steps that serves_all may take.
const SEARCH: u64 = 250_000;
/// A type with this many unshared nodes isn't stated.
const MOST: f64 = 3000.0;
/// How often the printer is asked for the lets that have no type yet.
const ROUNDS: u32 = 3;

impl Tr {
    pub fn has(&mut self, a: A, h: Has, t: T, n: u32) {
        if !on() || self.open.is_none() || self.l.dec.on || self.l.rec.on || matches!(self.l.o.n(a), AN::Var(_) | AN::Global(..) | AN::Univ(_) | AN::Nat(_) | AN::Dim(_) | AN::Hole) { return }
        let v = self.l.types.0.entry(a).or_default();
        match v.iter_mut().find(|x| x.0 == h) { Some(x) => x.2 += n, None => if v.len() < 8 { v.push((h, t, n)) } }
    }
    /// f is the main part of a constant of the type t at xs. Notes the type of the call at its arguments up to the last named one.
    pub fn has_rest(&mut self, mut f: A, mut t: E, sig: &Arc<Sig>, xs: &[E]) {
        let n = xs.len().min(sig.params.len());
        let Some(k) = (0..sig.params.len()).rposition(|i| sig.params[i].mode != Mode::Explicit || sig.takes[i]).map(|k| k + 1) else { return };
        if k >= n || sig.params.iter().any(|p| p.plain) || sig.params[k..].iter().any(|p| matches!(p.kind, PK::Type { .. })) { return }
        for _ in k..n { let AN::App(g, _) = self.l.o.n(f) else { return }; f = g }
        let Some([x]) = self.l.types.0.get_mut(&f).map(|v| &mut v[..]) else { return };
        let Has::Rest(_) = x.0 else { return };
        x.0 = Has::After(self.l.types.2.len() as u32);
        for _ in 0..k { let N::Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        self.l.types.2.push((sig.clone(), t, xs[..k].to_vec()));
    }
    /// Before the slots of an item are marked, in their order.
    pub fn begin_types(&mut self) { self.l.types.6 = self.l.types.5.clone() }
    /// The slot with its shared parts marked.
    pub fn with_types(&mut self, s: &Slot) -> Slot {
        let (mut s, proof) = (s.clone(), matches!(s.kind, "thm" | "aux"));
        if !on() || self.open.is_none() || s.mutual != 0 || !matches!(s.body, Body::Term(_) | Body::Hole) { return s }
        let was = (self.l.in_proof, self.l.sites.frozen, self.cx.mark(), self.cx.k.steps);
        (self.l.sites.frozen, self.cx.k.steps) = (true, 0);
        let (levels, vars) = (s.levels.clone(), s.binders.iter().map(|b| b.var).collect::<Vec<V>>());
        if let (Body::Term(b), true) = (&s.body, proof && crate::table::on() && s.unfolding.is_empty() && !matches!(self.l.o.n(s.result), AN::Unfold(..))) {
            self.l.in_proof = true;
            let mut rs: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result, *b]).collect();
            self.state_all(&mut rs, &Scope { line: vec![], levels: &levels, vars: &[], body: true }, Some(&s));
            (s.body, s.result) = (Body::Term(rs.pop().unwrap()), rs.pop().unwrap());
            for (x, t) in s.binders.iter_mut().zip(rs) { x.ty = t }
        } else {
            self.l.in_proof = s.kind == "aux";
            for b in &mut s.binders { b.ty = self.state_types(b.ty, &Scope { line: vec![], levels: &levels, vars: &vars, body: false }) }
            let line = match self.l.o.n(s.result) { AN::Unfold(k, _) if k < INLINE => self.l.split.unfolds[k as usize].clone(), _ => vec![] };
            s.result = self.state_types(s.result, &Scope { line, levels: &levels, vars: &vars, body: false });
            if let Body::Term(b) = &mut s.body {
                self.l.in_proof = proof;
                *b = self.state_types(*b, &Scope { line: s.unfolding.clone(), levels: &levels, vars: &vars, body: true });
            }
        }
        (self.l.in_proof, self.l.sites.frozen, self.cx.k.steps) = (was.0, was.1, was.3);
        self.cx.drop_to(was.2);
        self.l.types.6.remove(&s.name);
        s
    }
    /// Notes the parts of items that the stated types have brought into a text with these names.
    pub fn types_use<'a>(&mut self, names: impl Iterator<Item = &'a String>) { self.l.used.extend(names.filter_map(|n| self.l.types.1.get(n))) }
    /// As has, for a type that follows from the term alone. t is the trace of the whole term.
    pub fn has_own(&mut self, a: A, h: Has, t: T) { self.has(a, h, t, 0); if self.l.types.0.contains_key(&a) { self.l.types.3.entry(a).or_insert((h, t)); } }
    /// The type of the closed term a, if it is small and closed, and neither needs a shut definition unfolded.
    pub fn own_type(&mut self, a: A) -> Option<A> {
        let (h, t) = *self.l.types.3.get(&a)?;
        let (m, mode) = (self.cx.mark(), self.cx.k.mode);
        (self.l.sites.frozen, self.l.in_proof, self.cx.k.steps) = (true, false, 0);
        let u = attempt(|| self.written(h));
        (self.l.sites.frozen, self.cx.k.mode) = (false, mode);
        self.cx.push(t);
        let t = self.cx.take(m);
        let items = self.items_of(t);
        u.ok().filter(|&u| self.l.o.tree(u) < 2000 && !self.constructed(a) && self.free(u).is_empty() && self.line(&items).is_empty())
    }
    pub fn free(&mut self, a: A) -> Rc<[V]> {
        if let Some(r) = self.l.types.4.get(&a) { return r.clone() }
        let (n, mut kids) = (self.l.o.n(a), vec![]);
        let v = self.l.o.parts(n, |x| if x != NONE { kids.push(x) });
        let sets: Vec<Rc<[V]>> = kids.iter().map(|&x| self.free(x)).collect();
        let under = |k: usize| match n { AN::Lam(..) => true, AN::Pi(..) | AN::Sigma(..) | AN::TLam(..) => k == 1, AN::Let(..) => k + 1 == kids.len(), AN::Coe(..) => k == 2, _ => false };
        let mut r: Vec<V> = sets.iter().enumerate().flat_map(|(k, s)| s.iter().copied().filter(move |&x| !under(k) || Some(x) != v)).collect();
        if let AN::Var(v) | AN::Inst(v, _) = n { r.push(v) }
        r.sort(); r.dedup();
        let r = sets.into_iter().find(|s| **s == r[..]).unwrap_or_else(|| r.into());
        self.l.types.4.insert(a, r.clone());
        r
    }
    /// Are the variables of u bound where a let of a stands? outer: those that are bound around all lets.
    fn within(&mut self, u: A, a: A, outer: &[V]) -> bool {
        let (x, y) = (self.free(u), self.free(a));
        let depth = |v: &V| self.l.o.vars[*v as usize].depth;
        let top = y.iter().map(depth).max().unwrap_or(0);
        x.iter().all(|v| y.contains(v) || outer.contains(v) || depth(v) < top)
    }
    /// a proves p in the shape s, if nothing else is known of it.
    pub fn has_else(&mut self, a: A, s: Sh, p: E) { if !self.l.types.0.contains_key(&a) { self.has(a, Has::Form(s, p), 0, 0) } }
    /// Gives b the types of a, if it has none.
    pub fn has_as(&mut self, a: A, b: A) { if a != b { if let Some(v) = self.l.types.0.get(&a).cloned() { self.l.types.0.entry(b).or_insert(v); } } }
    fn written(&mut self, h: Has) -> A {
        match h {
            Has::Type(t) => self.ty(t),
            Has::TypeOf(e) => { let t = self.cx.infer(e); self.ty(t) }
            Has::Code(t) => { let (l, a) = (self.alev(t), self.ty(t)); self.l.o.call("Coded", &l, &[a]) }
            Has::Form(s, p) => { if !self.has_shape(s, p) { crate::fail!("internal", "no such form") } self.form_ty(s, p) }
            Has::After(k) => {
                let (sig, mut t, mut xs) = self.l.types.2[k as usize].clone();
                let from = xs.len();
                for p in &sig.params[from..] {
                    let N::Pi(d, b) = self.cx.n(t) else { unreachable!() };
                    let d = self.cx.inst(d, &xs);
                    let x = self.fresh(t, d, if let PK::Proof(s) = p.kind { proof_tag(s) } else { DATA }, &xs);
                    xs.push(x);
                    t = b;
                }
                let r = self.cx.inst(t, &xs);
                let r = if let Res::Proof(s) = sig.res { self.form_ty(s, r) } else { self.ty(r) };
                xs[from..].iter().rev().fold(r, |r, &x| { let (v, a) = (self.v(x, false), self.local_ty(x, false)); self.l.o.mk(AN::Pi(Mode::Explicit, v, a, r)) })
            }
            Has::Universe(t) => { let l = self.alev(t); self.l.o.univ(&l) }
            Has::Rest(_) => unreachable!(),
        }
    }
    /// The term r with each shared part marked: with the type to state, or to be written at each use.
    fn state_types(&mut self, r: A, scope: &Scope) -> A { let mut rs = [r]; self.state_all(&mut rs, scope, None); rs[0] }
    /// The same for the binders' types, the result and the proof of a slot, which share their lets.
    fn state_all(&mut self, rs: &mut [A], scope: &Scope, slot: Option<&Slot>) {
        let mut out = Map::default();
        let old = self.l.o.nodes.len() as A;
        // The parts that occur more than once. A term that no let can bind is written each time, so its parts count each time too.
        let (mut count, mut todo): (Map<A, u8>, _) = (Map::default(), rs.to_vec());
        while let Some(a) = todo.pop() {
            let n = count.entry(a).or_default();
            if *n == 2 { continue }
            *n += 1;
            if *n == 1 || !self.l.types.0.contains_key(&a) { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); }
        }
        let mut shared: Set<A> = count.into_iter().filter(|&(a, n)| n == 2 && self.l.types.0.contains_key(&a)).map(|x| x.0).collect();
        // Parents come before their parts. For each term: how often it is wanted, how often written, and whether it is in the heap.
