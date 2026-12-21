






                    let d = self.vars[v as usize].depth;
                    let r = self.subst(b, &[(v, x)].into_iter().collect(), d, &mut Map::default());
                    return r;
                    seen.insert(a, r);
                _ => unreachable!(),
                AN::App(f, _) | AN::Named(f, ..) if gone[a] => { to[a] = to[f as usize]; continue }
                AN::App(g, x)
                AN::Case(c, s, b) => AN::Case(to[c as usize], s, to[b as usize]),
                AN::Coe(v, l) => { let xs = self.lists[l as usize].clone(); let xs = [xs[0], xs[1], inner(self, xs[2]), go!(xs[3])]; AN::Coe(v, self.list(&xs)) }
                AN::Coe(v, xs) => AN::Coe(v, all(self, xs, true)),
                AN::Elim(x, ms, cs) => AN::Elim(to[x as usize], all(self, ms, true), all(self, cs, true)),
                AN::Lam(v, b) => AN::Lam(v, inner(self, b)),
                AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), inner(self, b)),
                AN::Pi(v, t, b) => AN::Pi(v, go!(t), inner(self, b)),
                AN::Record(l, xs) => AN::Record(all(self, l, false), all(self, xs, true)),
                AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), inner(self, b)),
                AN::TLam(v, t, b) => AN::TLam(v, go!(t), inner(self, b)),
                AN::Tuple(xs) => AN::Tuple(all(self, xs, true)),
                if let (AN::Lam(v, b), true) = (self.n(g), g != f) {
                let (g, x) = (go!(f), go!(x));
                n => self.map(n, &mut |_, x| to[x as usize]),
                }
            _ => false,
            _ => {}
            AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
            AN::App(a, b) | AN::Named(a, _, _, b) | AN::Ann(a, b) | AN::Case(a, _, b) => { f(a); f(b) }
            AN::App(f, _) | AN::Named(f, ..) | AN::Proj(f, _) | AN::Let(_, _, _, f) | AN::TLam(_, _, f) => self.inferable(f),
            AN::App(f, x) => {
            AN::App(g, x) => AN::App(go!(g), go!(x)),
            AN::Case(c, s, b) => AN::Case(c, s, go!(b)),
            AN::Coe(v, x) => { l(x).for_each(f); return Some(v) }
            AN::Coe(v, xs) => AN::Coe(v, all!(xs)),
            AN::Elim(a, x, y) => { f(a); l(x).chain(l(y)).for_each(f) }
            AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
            AN::Lam(v, b) => AN::Lam(v, go!(b)),
            AN::Lam(v, b) => { f(b); return Some(v) }
            AN::Let(v, a, b, c) => { f(a); f(b); f(c); return Some(v) }
            AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), go!(b)),
            AN::Named(g, m, s, x) => AN::Named(go!(g), m, s, go!(x)),
            AN::Pi(v, a, b) | AN::Sigma(v, a, b) | AN::TLam(v, a, b) => { f(a); f(b); return Some(v) }
            AN::Pi(v, t, b) => AN::Pi(v, go!(t), go!(b)),
            AN::Proj(a, _) | AN::Unfold(_, a) => f(a),
            AN::Proj(x, l) => AN::Proj(go!(x), l),
            AN::Record(_, x) | AN::Tuple(x) => l(x).for_each(f),
            AN::Record(l, xs) => AN::Record(l, all!(xs)),
            AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), go!(b)),
            AN::TLam(v, t, b) => AN::TLam(v, go!(t), go!(b)),
            AN::Tuple(xs) => AN::Tuple(all!(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
            AN::Var(_) | AN::Global(..) | AN::Ann(..) | AN::Pi(..) | AN::Sigma(..) | AN::Univ(_) | AN::Coe(..) | AN::Elim(..) => true,
            AN::Var(v) => return Some(v),
            AN::Var(v) => { let r = by.get(&v).copied().unwrap_or(a); seen.insert(a, r); return r }
            if !seen.insert(a) { continue }
            if !seen.insert(a) { continue }
            if let AN::Var(v) = self.n(a) { r.insert(v); }
            if self.n(a) == AN::Var(v) { return true }
            if self.parts(self.n(a), |x| parts.push(x)) != Some(v) { todo.append(&mut parts) } else { parts.clear() }
            if to[a] == NONE { continue }
            if to[a] == NONE { continue }
            less.remove(&v);
            let all = |o: &mut Out, l: List, terms: bool| { let xs: Vec<u32> = lists[l as usize].iter().map(|&x| if terms { to[x as usize] } else { x }).collect(); o.list(&xs) };
            let inner = |o: &mut Out, b| o.subst(b, &less, low, &mut Map::default());
            let mut less = by.clone();
            let n = match n {
            let n = match old[a] {
            let r = self.mk(n);
            match old[a] { AN::App(f, _) | AN::Named(f, ..) if gone[a] => to[f as usize] = 0, n => { self.parts(n, |x| to[x as usize] = 0); } }
            n => n,
            n => self.map(n, &mut |o, x| o.subst(x, by, low, seen)),
            return r;
            seen.insert(a, r);
            self.parts(self.n(a), |x| todo.push(x));
            to[a] = self.mk(n);
            }
            };
            };
        (self.table, self.listtable, self.depths, self.tree_sizes) = Default::default();
        (self.table, self.listtable, self.symtable, self.depths, self.tree_sizes) = Default::default();
        // A binder of one of the variables hides it in its scope.
        deep();
        false
        for a in (0..old.len()).rev() {
        for a in 0..old.len() {
        for r in roots.iter() { to[**r as usize] = 0 }
        for r in roots.iter_mut() { **r = to[**r as usize] }
        if let Some(&a) = self.table.get(&n) { return a }
        if let Some(&i) = self.listtable.get(xs) { return i }
        if let Some(&i) = self.symtable.get(s) { return i }
        if let Some(&r) = seen.get(&a) { return r }
        if let Some(v) = self.parts(n, |_| {}).filter(|v| by.contains_key(v) && !matches!(n, AN::Var(_))) {
        if seen.is_empty() { self.replaced.extend(by.keys()) }
        if self.depth(a) < low || by.is_empty() { return a }
        if self.is_optional(a) { return false }
        if self.vars.is_empty() && hint != "_" { self.blank(); }
        let (mut d, mut s) = (0, 1u32);
        let (mut r, mut seen, mut todo) = (Set::default(), Set::default(), ts.to_vec());
        let (mut seen, mut todo) = (Set::default(), ts.to_vec());
        let (mut seen, mut todo, mut parts) = (Set::default(), vec![a], vec![]);
        let (old, lists) = (std::mem::take(&mut self.nodes), std::mem::take(&mut self.lists));
        let hint = self.sym(hint);
        let k = self.nats.iter().position(|m| *m == n).unwrap_or_else(|| { self.nats.push(n); self.nats.len() - 1 });
        let l = |l: List| self.lists[l as usize].iter().copied();
        let mut to = vec![NONE; old.len()];
        let n = match n {
        let n = self.n(a);
        let r = self.mk(n);
        let v = self.parts(n, |x| { d = d.max(self.depths[x as usize]); s = s.saturating_add(self.tree_sizes[x as usize]) });
        macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = self.lists[$l as usize].clone().into_iter().map(|x| go!(x)).collect(); self.list(&xs) }} }
        macro_rules! go { ($x:expr) => { f(self, $x) } }
        macro_rules! go { ($x:expr) => { self.subst($x, by, low, seen) } }
        match n {
        match n {
        match self.n(a) {
        None
        r
        r
        seen.insert(a, r);
        seen.len()
        self.depths.push(d.max(v.map_or(0, |v| self.vars[v as usize].depth)));
        self.lists.clear();
        self.lists.len() as List - 1
        self.lists.push(xs.to_vec());
        self.listtable.insert(xs.to_vec(), self.lists.len() as List - 1);
        self.mk(AN::Nat(k as u32))
        self.nodes.len() as A - 1
        self.nodes.push(n);
        self.nodes.shrink_to_fit();
        self.syms.len() as Sym - 1
        self.syms.push(s.into());
        self.symtable.insert(s.into(), self.syms.len() as Sym - 1);
        self.table.insert(n, self.nodes.len() as A - 1);
        self.tree_sizes.push(s);
        self.vars.len() as V - 1
        self.vars.push(Var { hint, depth });
        std::mem::swap(&mut self.lists, &mut { lists.clone() });
        while let Some(a) = todo.pop() {
        while let Some(a) = todo.pop() {
        while let Some(a) = todo.pop() { if seen.insert(a) { self.parts(self.n(a), |x| todo.push(x)); } }
        }
        }
        }
        }
        }
        }
        }
        }
        };
    /// "thm", "aux" (such a lemma), "def", "opaque" (Lean's opaque constant) or "data".
    /// (x : A) × B
    /// 0 or 1 of the interval
    /// A global name, unique in the whole library, and its levels as text ("u, v + 1", or "" for none). The name _ is a term left to antt.
    /// A new node, which is not looked up.
    /// A type and a term of that type. It prints as let a : T = e in a.
    /// A variable of the interval has twice the level where its line starts, and those of ind.rs's own terms have 0.
    /// a with the terms of `by` for its variables, whose depths are at least low. The caller sees to it that no binder in a captures a variable of these terms.
    /// Calls f on the terms directly below a node, and gives the variable that the node is or binds.
    /// Checked only.
    /// Checked only. A list of labels and a list of terms.
    /// Checked only. An index into Out::nats.
    /// Checked only. It also binds a variable of the interval.
    /// coe r s (i. A) a, with the list r, s, A, a
    /// elim x as motives [ cases ]. The motives are λs, and the cases are Case nodes.
    /// f {x = a} or f ⦃x = a⦄
    /// Is v free in a? A binder of v is skipped whole, with its type and a let's value.
    /// Keeps only what the roots reach, with f for each application f x that is gone, and numbers it anew. No term can be made afterward but by push.
    /// Neighbors with the same nonzero number form one mutual block.
    /// No body, because it wasn't asked for or its translation failed.
    /// The constructor (a Global, printed without levels, or _ for all others), a shape, and the body under one Lam for each letter of the shape:
    /// The definitions that antt may unfold while it checks the body.
    /// The fields, each with its label, variable and type. All binders are parameters.
    /// The first `params` binders are parameters, and the rest are indices.
    /// The greatest depth of a variable in a, free or bound.
    /// The Lean name, or "" for a lemma that the translator cut out of a proof.
    /// The node with f applied to each of its parts.
    /// The number of different nodes in the terms.
    /// The number of nodes, a shared one counted at each use.
    /// The steps that kernel.rs took for the item.
    /// The type (_ to leave it out), the value and the body.
    /// The variables for which subst has put terms.
    /// The variables that occur in the terms, free or bound.
    /// Twice the level of the Lean local that the variable stands for, and one more for that local's code (README.md), so inner binders are deeper.
    /// Type at a level as text
    /// unfold … in e. The number is the key by which print::Opts gives the names.
    /// Variable 0, which no term mentions.
    /// Where a λ comes to stand at the head of an application, the application is reduced.
    /// x is a field, r a recursive field, and h (right after an r) its hypothesis. So "xrh" prints as c a (t → ih) ↦ body.
    /// x ≡ y in the type t
    /// λ (x : T). body
    Ann(A, A),
    App(A, A),
    Case(A, Sym, A),
    Coe(V, List),
    Data { params: usize, ctors: Vec<(String, A)> },
    depths: Vec<u32>,
    Dim(u8),
    Elim(A, List, List),
    Global(Sym, Sym),
    Hole,
    Lam(V, A),
    Let(V, A, A, A),
    listtable: Map<Vec<u32>, List>,
    Named(A, Mode, Sym, A),
    Nat(u32),
    Pi(V, A, A),
    Proj(A, Sym),
    pub abbrev: bool,
    pub depth: u32,
    pub fn app(&mut self, f: A, x: A) -> A { self.mk(AN::App(f, x)) }
    pub fn apps(&mut self, f: A, xs: &[A]) -> A { xs.iter().fold(f, |f, &x| self.app(f, x)) }
    pub fn blank(&mut self) -> V { if self.vars.is_empty() { self.new_var("_", 0); } 0 }
    pub fn call(&mut self, name: &str, levels: &str, xs: &[A]) -> A { let f = self.global(name, levels); self.apps(f, xs) }
    pub fn case(&mut self, ctor: A, shape: &str, vars: &[V], body: A) -> A { let (s, b) = (self.sym(shape), self.lams(vars, body)); self.mk(AN::Case(ctor, s, b)) }
    pub fn dag_size(&self, ts: &[A]) -> usize {
    pub fn depth(&self, a: A) -> u32 { self.depths[a as usize] }
    pub fn elim(&mut self, x: A, motives: &[A], cases: &[A]) -> A { let (m, c) = (self.list(motives), self.list(cases)); self.mk(AN::Elim(x, m, c)) }
    pub fn global(&mut self, name: &str, levels: &str) -> A { let (n, l) = (self.sym(name), self.sym(levels)); self.mk(AN::Global(n, l)) }
    pub fn inferable(&self, a: A) -> bool {
    pub fn is_free(&self, v: V, a: A) -> bool {
    pub fn is_optional(&self, a: A) -> bool { matches!(self.n(a), AN::Ann(_, e) if matches!(self.n(e), AN::Unfold(OPTIONAL, _))) }
    pub fn keep(&mut self, roots: &mut [&mut A], gone: &[bool]) {
    pub fn known(&self, n: AN) -> Option<A> { self.table.get(&n).copied() }
    pub fn known_sym(&self, s: &str) -> Option<Sym> { self.symtable.get(s).copied() }
    pub fn lam(&mut self, v: V, b: A) -> A { self.mk(AN::Lam(v, b)) }
    pub fn lams(&mut self, vs: &[V], b: A) -> A { vs.iter().rev().fold(b, |b, &v| self.lam(v, b)) }
    pub fn list(&mut self, xs: &[u32]) -> List {
    pub fn map(&mut self, n: AN, f: &mut dyn FnMut(&mut Out, A) -> A) -> AN {
    pub fn mk(&mut self, n: AN) -> A {
    pub fn n(&self, a: A) -> AN { self.nodes[a as usize] }
    pub fn named(&mut self, f: A, m: Mode, x: &str, a: A) -> A { if m == Mode::Explicit { return self.app(f, a) } let x = self.sym(x); self.mk(AN::Named(f, m, x, a)) }
    pub fn nat(&mut self, n: Big) -> A {
    pub fn new_var(&mut self, hint: &str, depth: u32) -> V {
    pub fn optional(&mut self, t: A, e: A) -> A { let e = self.mk(AN::Unfold(OPTIONAL, e)); self.mk(AN::Ann(t, e)) }
    pub fn parts(&self, n: AN, mut f: impl FnMut(A)) -> Option<V> {
    pub fn path(&mut self, levels: &str, t: A, x: A, y: A) -> A { let f = self.global("◌≡◌", levels); let f = self.named(f, Mode::Implicit, "A", t); self.apps(f, &[x, y]) }
    pub fn proj(&mut self, a: A, l: &str) -> A { let l = self.sym(l); self.mk(AN::Proj(a, l)) }
    pub fn push(&mut self, n: AN) -> A { self.nodes.push(n); self.nodes.len() as A - 1 }
    pub fn subst(&mut self, a: A, by: &Map<V, A>, low: u32, seen: &mut Map<A, A>) -> A {
    pub fn sym(&mut self, s: &str) -> Sym {
    pub fn text(&self, s: Sym) -> &str { &self.syms[s as usize] }
    pub fn tree_size(&self, a: A) -> u32 { self.tree_sizes[a as usize] }
    pub fn tuple(&mut self, xs: &[A]) -> A { let l = self.list(xs); self.mk(AN::Tuple(l)) }
    pub fn univ(&mut self, l: &str) -> A { let l = self.sym(l); self.mk(AN::Univ(l)) }
    pub fn var(&mut self, v: V) -> A { self.mk(AN::Var(v)) }
    pub fn variables(&self, ts: &[A]) -> Set<V> {
    pub hint: Sym,
    pub kind: &'static str,
    pub lean: String,
    pub levels: Vec<String>, pub binders: Vec<Binder>, pub result: A, pub body: Body,
    pub lists: Vec<Vec<u32>>,
    pub mutual: u32,
    pub name: String,
    pub nats: Vec<Big>,
    pub nodes: Vec<AN>,
    pub replaced: Set<V>,
    pub steps: u64,
    pub unfolding: Vec<String>,
    pub vars: Vec<Var>,
    Record(List, List),
    Record(Vec<(String, V, A)>),
    Sigma(V, A, A),
    syms: Vec<String>,
    symtable: Map<String, Sym>,
    table: Map<AN, A>,
    Term(A),
    TLam(V, A, A),
    tree_sizes: Vec<u32>,
    Tuple(List),
    Unfold(u32, A),
    Univ(Sym),
    Var(V),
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! AnTT's terms and declarations, as the translation builds them and print.rs writes them out.
//! Each translated item has one arena of terms (Out), in which equal terms are one node. Variables are named.
/// A binder of a signature.
/// A node. "Checked only" says that antt can't infer the term's type, so the term must stand where its type is known.
/// A term: the index of its node in Out.
/// A variable. Two binders with one V bind the same thing at the same type, so terms over it can be shared.
/// An interned list of terms or of strings.
/// An interned string.
/// Ann(t, Unfold(OPTIONAL, e)) is checked only: it prints as e, and with the type t only where a let binds it.
/// Ann(t, Unfold(STATED, e)) is e, and a let of e states the type t. Unfold(INLINE, e) is e, which no let binds.
/// No term. It is never a part of a node.
/// One AnTT declaration.
impl Out {
pub const INLINE: u32 = u32::MAX - 2;
pub const NONE: A = u32::MAX;
pub const OPTIONAL: u32 = u32::MAX;
pub const STATED: u32 = u32::MAX - 1;
pub enum AN {
pub enum Body {
pub enum Mode { Explicit, Implicit, Inst }
pub struct Binder { pub mode: Mode, pub name: String, pub var: V, pub ty: A }
pub struct Out {
pub struct Slot {
pub struct Var {
pub type A = u32;
pub type List = u32;
pub type Sym = u32;
pub type V = u32;
use crate::big::Big;
use crate::util::*;
}
}
}
}
}
}
