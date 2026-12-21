// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AnTT's terms, hash-consed in one arena for each thread, with named variables.
use crate::big::Big;
use crate::util::*;

pub type A = u32;
/// An interned string.
pub type Sym = u32;
/// A variable. Two binders with one V bind the same thing at the same type, so terms over it can be shared.
pub type V = u32;
pub type List = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mode { Explicit, Implicit, Inst }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AN {
    Var(V),
    /// A global name (unique over the tree, base included) and its levels as text, "" if it has none: "u, v + 1".
    Global(Sym, Sym),
    App(A, A),
    /// f {x = a} or f ⦃x = a⦄
    Named(A, Mode, Sym, A),
    /// Checked only. Also binds a dimension.
    Lam(V, A),
    Pi(Mode, V, A, A),
    /// (x : A) × B, always binary
    Sigma(V, A, A),
    Let(V, A, A, A),
    /// type, term: a typed let that gives the term back
    Ann(A, A),
    Proj(A, Sym),
    /// Checked only. A list of labels and a list of terms.
    Record(List, List),
    /// Checked only.
    Tuple(List),
    /// Type at a level as text
    Univ(Sym),
    /// Checked only, so it prints as it stands; where it must be inferred it is under Ann.
    Nat(u32),
    /// 0 or 1 of the interval
    Dim(u8),
    /// coe r s (i. A) a; the list is r, s, A, a
    Coe(V, List),
    /// A proof, with a key for Opts::unfold.
    Unfold(u32, A),
    Hole,
    /// elim scrutinee as motives [ cases ]; inferred. The motives are terms (λs), the cases Case nodes.
    Elim(A, List, List),
    /// The constructor (a Global, its levels not printed), a shape and the body under one Lam for each letter of the shape:
    /// x a field or a dimension, r a recursive field, h (right after an r) its hypothesis. So "xrh" is c a (t → ih) ↦ body.
    Case(A, Sym, A),
    /// Text with holes, one for each term of the list. The first character is i (inferred) or c (checked only) and is not printed.
    /// $ is the term as an atom; $. is a Lam as "x. body"; $g is a Global's bare name; $, is the term without brackets. Nothing is shared out of a hole behind a ↦.
    Raw(Sym, List),
    /// λ (x : T). body
    TLam(V, A, A),
    /// A Global or a numeral at which something was left out: an index into Out::sites.
    Site(u32, A),
    /// A rule's answer (dec.rs): an index into Out::sites.
    Mark(u32, A),
    /// let instance x' = x in body
    Inst(V, A),
}

/// Names with explicit arguments, the heads that the library's statements have in their place, and the label of the first argument if that is implicit.
pub const HEADS: [(&str, &str, &str); 10] = [("Path", "◌≡◌", "A"), ("Allᵖ", "∀ᵖ", "α"), ("Existsᵖ", "∃ᵖ", "α"), ("Eqᵖ", "◌≡ᵖ◌", "A"), ("Andᵖ", "◌∧ᵖ◌", ""), ("Orᵖ", "◌∨ᵖ◌", ""), ("Iffᵖ", "◌↔ᵖ◌", ""), ("Notᵖ", "¬ᵖ◌", ""), ("Trueᵖ", "⊤ᵖ", ""), ("Falseᵖ", "⊥ᵖ", "")];
pub const NONE: A = u32::MAX;
/// Ann(t, Unfold(OPT, e)) is checked only: it prints as e, and with its type where it is shared.
pub const OPT: u32 = u32::MAX;
/// Unfold(INT, e) opens the sealed ℤ for e.
pub const INT: u32 = u32::MAX - 1;
/// Ann(t, Unfold(STATED, e)) is e, and a let of e states the type t. Unfold(INLINE, e) is e, which no let binds.
pub const STATED: u32 = u32::MAX - 3;
pub const INLINE: u32 = u32::MAX - 4;
pub const INT_HANDLE: &str = "Int-computes";
pub struct Var { pub hint: Sym, /// rises along every scope
    pub depth: u32,
    /// Its type if known, else NONE: with it a repeated λ can be shared, as λ (x : T). e
    pub ty: A }

#[derive(Default)]
pub struct Out {
    pub nodes: Vec<AN>,
    /// The greatest depth of a free variable is not kept: the printer computes what it needs.
    table: Map<AN, A>,
    pub syms: Vec<String>,
    symtable: Map<String, Sym>,
    pub lists: Vec<Vec<u32>>,
    listtable: Map<Vec<u32>, List>,
    pub nats: Vec<Big>,
    pub vars: Vec<Var>,
    depths: Vec<u32>,
    trees: Vec<u32>,
    /// The variables for which subst has put terms.
    pub replaced: Set<V>,
    /// The item's levels, and how they are printed
    pub levels: Vec<(String, String)>,
    /// Parameters that Lean's text does not name
    pub anon: Set<V>,
    /// The key of the exact term, and whether the call needs its type from outside.
    pub sites: Vec<(u64, bool)>,
    /// The proofs whose forms stand where antt refuses them, in the last readable text.
    pub refused: Vec<A>,
    /// inst::call_of's answers.
    pub full: Map<A, A>,
    /// note.rs: what may stand for a term where its type is known.
    pub alts: Map<A, A>,
    /// note.rs: how an instance reads where it is written.
    pub written: Map<A, A>,
    /// note.rs: how a call reads if its instance has to be written.
    pub shown: Map<A, A>,
}
impl Out {
    pub fn n(&self, a: A) -> AN { deep(); self.nodes[a as usize] }
    /// The terms directly below a node, and the variable that it names or binds.
    pub fn parts(&self, n: AN, mut f: impl FnMut(A)) -> Option<V> {
        let l = |l: List| self.lists[l as usize].iter().copied();
        match n {
            AN::Var(v) => return Some(v),
            AN::App(a, b) | AN::Named(a, _, _, b) | AN::Ann(a, b) | AN::Case(a, _, b) => { f(a); f(b) }
            AN::Lam(v, b) | AN::Inst(v, b) => { f(b); return Some(v) }
            AN::Pi(_, v, a, b) | AN::Sigma(v, a, b) | AN::TLam(v, a, b) => { f(a); f(b); return Some(v) }
            AN::Let(v, a, b, c) => { f(a); f(b); f(c); return Some(v) }
            AN::Proj(a, _) | AN::Unfold(_, a) | AN::Site(_, a) | AN::Mark(_, a) => f(a),
            AN::Record(_, x) | AN::Tuple(x) | AN::Raw(_, x) => l(x).for_each(f),
            AN::Coe(v, x) => { l(x).for_each(f); return Some(v) }
            AN::Elim(a, x, y) => { f(a); l(x).chain(l(y)).for_each(f) }
            _ => {}
        }
        None
    }
    /// The greatest depth of a variable in a, free or bound.
    pub fn depth(&self, a: A) -> u32 { self.depths[a as usize] }
    /// The size as a tree.
    pub fn tree(&self, a: A) -> u32 { self.trees[a as usize] }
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
    /// The variables that stand in the terms, free or bound.
    pub fn variables(&self, ts: &[A]) -> Set<V> {
        let (mut r, mut seen, mut todo) = (Set::default(), Set::default(), ts.to_vec());
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
