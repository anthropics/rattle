// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT's terms and declarations, as the translation builds them and print.rs writes them out.
//! Each translated item has one arena of terms (Out), in which equal terms are one node. Variables are named.
use crate::big::Big;
use crate::util::*;

/// A term: the index of its node in Out.
pub type A = u32;
/// An interned string.
pub type Sym = u32;
/// A variable. Two binders with one V bind the same thing at the same type, so terms over it can be shared.
pub type V = u32;
/// An interned list of terms or of strings.
pub type List = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mode { Explicit, Implicit, Inst }

/// A node. "Checked only" says that antt can't infer the term's type, so the term must stand where its type is known.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AN {
    Var(V),
    /// A global name, unique in the whole library, and its levels as text ("u, v + 1", or "" for none). The name _ is a term left to antt.
    Global(Sym, Sym),
    App(A, A),
    /// f {x = a} or f ⦃x = a⦄
    Named(A, Mode, Sym, A),
    /// Checked only. It also binds a variable of the interval.
    Lam(V, A),
    Pi(V, A, A),
    /// (x : A) × B
    Sigma(V, A, A),
    /// The type (_ to leave it out), the value and the body.
    Let(V, A, A, A),
    /// A type and a term of that type. It prints as let a : T = e in a.
    Ann(A, A),
    Proj(A, Sym),
    /// Checked only. A list of labels and a list of terms.
    Record(List, List),
    /// Checked only.
    Tuple(List),
    /// Type at a level as text
    Univ(Sym),
    /// Checked only. An index into Out::nats.
    Nat(u32),
    /// 0 or 1 of the interval
    Dim(u8),
    /// coe r s (i. A) a, with the list r, s, A, a
    Coe(V, List),
    /// unfold … in e. The number is the key by which print::Opts gives the names.
    Unfold(u32, A),
    /// elim x as motives [ cases ]. The motives are λs, and the cases are Case nodes.
    Elim(A, List, List),
    /// The constructor (a Global, printed without levels, or _ for all others), a shape, and the body under one Lam for each letter of the shape:
    /// x is a field, r a recursive field, and h (right after an r) its hypothesis. So "xrh" prints as c a (t → ih) ↦ body.
    Case(A, Sym, A),
    /// λ (x : T). body
    TLam(V, A, A),
}

/// No term. It is never a part of a node.
pub const NONE: A = u32::MAX;
/// Ann(t, Unfold(OPTIONAL, e)) is checked only: it prints as e, and with the type t only where a let binds it.
pub const OPTIONAL: u32 = u32::MAX;
/// Ann(t, Unfold(STATED, e)) is e, and a let of e states the type t. Unfold(INLINE, e) is e, which no let binds.
pub const STATED: u32 = u32::MAX - 1;
pub const INLINE: u32 = u32::MAX - 2;
pub struct Var {
    pub hint: Sym,
    /// Twice the level of the Lean local that the variable stands for, and one more for that local's code (README.md), so inner binders are deeper.
    /// A variable of the interval has twice the level where its line starts, and those of ind.rs's own terms have 0.
    pub depth: u32,
}

#[derive(Default)]
pub struct Out {
    pub nodes: Vec<AN>,
    table: Map<AN, A>,
    syms: Vec<String>,
    symtable: Map<String, Sym>,
    pub lists: Vec<Vec<u32>>,
    listtable: Map<Vec<u32>, List>,
    pub nats: Vec<Big>,
    pub vars: Vec<Var>,
    /// The steps that kernel.rs took for the item.
    pub steps: u64,
    /// The variables for which subst has put terms.
    pub replaced: Set<V>,
    depths: Vec<u32>,
    tree_sizes: Vec<u32>,
}
impl Out {
    pub fn n(&self, a: A) -> AN { self.nodes[a as usize] }
    /// Calls f on the terms directly below a node, and gives the variable that the node is or binds.
    pub fn parts(&self, n: AN, mut f: impl FnMut(A)) -> Option<V> {
        let l = |l: List| self.lists[l as usize].iter().copied();
        match n {
            AN::Var(v) => return Some(v),
            AN::App(a, b) | AN::Named(a, _, _, b) | AN::Ann(a, b) | AN::Case(a, _, b) => { f(a); f(b) }
            AN::Lam(v, b) => { f(b); return Some(v) }
            AN::Pi(v, a, b) | AN::Sigma(v, a, b) | AN::TLam(v, a, b) => { f(a); f(b); return Some(v) }
            AN::Let(v, a, b, c) => { f(a); f(b); f(c); return Some(v) }
            AN::Proj(a, _) | AN::Unfold(_, a) => f(a),
            AN::Record(_, x) | AN::Tuple(x) => l(x).for_each(f),
            AN::Coe(v, x) => { l(x).for_each(f); return Some(v) }
            AN::Elim(a, x, y) => { f(a); l(x).chain(l(y)).for_each(f) }
            _ => {}
        }
        None
    }
    /// The greatest depth of a variable in a, free or bound.
    pub fn depth(&self, a: A) -> u32 { self.depths[a as usize] }
    /// The number of nodes, a shared one counted at each use.
    pub fn tree_size(&self, a: A) -> u32 { self.tree_sizes[a as usize] }
    /// The number of different nodes in the terms.
    pub fn dag_size(&self, ts: &[A]) -> usize {
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() { if seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        seen.len()
    }
    /// Is v free in a? A binder of v is skipped whole, with its type and a let's value.
    pub fn is_free(&self, v: V, a: A) -> bool {
        let (mut seen, mut todo, mut parts) = (Set::default(), vec![a], vec![]);
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if self.n(a) == AN::Var(v) { return true }
            if self.parts(self.n(a), |x| parts.push(x)) != Some(v) { todo.append(&mut parts) } else { parts.clear() }
        }
        false
    }
    /// The variables that occur in the terms, free or bound.
    pub fn variables(&self, ts: &[A]) -> Set<V> {
        let (mut r, mut seen, mut todo) = (Set::default(), Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if let AN::Var(v) = self.n(a) { r.insert(v); }
            self.parts(self.n(a), |x| todo.push(x));
        }
        r
    }
    pub fn optional(&mut self, t: A, e: A) -> A { let e = self.mk(AN::Unfold(OPTIONAL, e)); self.mk(AN::Ann(t, e)) }
    pub fn is_optional(&self, a: A) -> bool { matches!(self.n(a), AN::Ann(_, e) if matches!(self.n(e), AN::Unfold(OPTIONAL, _))) }
    pub fn inferable(&self, a: A) -> bool {
        if self.is_optional(a) { return false }
        match self.n(a) {
            AN::Var(_) | AN::Global(..) | AN::Ann(..) | AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) | AN::Coe(..) | AN::Elim(..) => true,
            AN::App(f, _) | AN::Named(f, ..) | AN::Proj(f, _) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) => self.inferable(f),
            _ => false,
        }
    }
    /// Variable 0, which no term mentions.
    pub fn blank(&mut self) -> V { if self.vars.is_empty() { self.new_var("_", 0); } 0 }
    pub fn nat(&mut self, n: Big) -> A {
        let k = self.nats.iter().position(|m| *m == n).unwrap_or_else(|| { self.nats.push(n); self.nats.len() - 1 });
        self.mk(AN::Nat(k as u32))
    }
    pub fn mk(&mut self, n: AN) -> A {
        if let Some(&a) = self.table.get(&n) { return a }
        let (mut d, mut s) = (0, 1u32);
        let v = self.parts(n, |x| { d = d.max(self.depths[x as usize]); s = s.saturating_add(self.tree_sizes[x as usize]) });
        self.tree_sizes.push(s);
        self.depths.push(d.max(v.map_or(0, |v| self.vars[v as usize].depth)));
        self.nodes.push(n);
        self.table.insert(n, self.nodes.len() as A - 1);
        self.nodes.len() as A - 1
