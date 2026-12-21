// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! Lean's terms and levels, hash-consed in one arena for each thread. Bound variables are indices.
//! A local is its level (above all levels in its scope), its type and a tag, so caches hold across scopes.
use crate::big::Big;
use crate::env::*;
use crate::kernel::Memo;
use crate::util::*;

pub type E = u32;
pub type L = u32;
/// An interned list of levels.
pub type Ls = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LN { Zero, Succ(L), Max(L, L), IMax(L, L), Param(Name) }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum N {
    Var(u32),
    /// level, type, tag (the translator's; the kernel ignores it)
    Local(u32, E, u32),
    /// level, type, and an index into Cx::lets for (value, tag)
    LetLocal(u32, E, u32),
    Sort(L),
    Const(Name, Ls),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(E, E, E),
    Proj(Name, u32, E),
    Nat(u32),
    Str(u32),
}
use N::*;

#[derive(Clone, Copy)]
pub struct Node {
    pub n: N, pub loose: u32, pub level: u32,
    /// The first node whose newest part is this one, or 0. Such a node is not in the table.
    up: E,
}

#[derive(Default)]
pub struct Cx {
    pub nodes: Vec<Node>,
    /// Open addressing; a slot has a hash in its high half and a node's number + 1 in the low.
    table: Vec<u64>,
    filled: usize,
    pub lnodes: Vec<LN>,
    ltable: Map<LN, L>,
    pub lss: Vec<Vec<L>>,
    lstable: Map<Vec<L>, Ls>,
    pub nats: Vec<Big>,
    nattable: Map<Big, u32>,
    pub strs: Vec<String>,
    strtable: Map<String, u32>,
    pub lets: Vec<(E, u32)>,
    lettable: Map<(E, u32), u32>,
    /// The name and kind of a Lam, Pi or Let, as first seen.
    pub binder: Map<E, (Name, Bi)>,
    /// The names that the item at hand gives its binders, and whether import records them.
    pub named: Map<E, Name>,
    pub naming: bool,
    /// dec_elim: whether a bound variable stands in a term, and the term without it
    pub has: std::cell::RefCell<Map<(E, u32), bool>>,
    pub lowered: Map<(E, u32), E>,
    pub k: crate::kernel::Caches,
    /// It serves what all threads share.
    pub side: bool,
}

impl N {
    #[inline]
    pub fn map(self, mut visit: impl FnMut(E, u32) -> E) -> N {
        match self {
            App(fun, arg) => App(visit(fun, 0), visit(arg, 0)),
            Lam(ty, body) => Lam(visit(ty, 0), visit(body, 1)),
            Pi(ty, body) => Pi(visit(ty, 0), visit(body, 1)),
            Let(ty, val, body) => Let(visit(ty, 0), visit(val, 0), visit(body, 1)),
            Proj(of, field, whole) => Proj(of, field, visit(whole, 0)),
            Var(_) | Local(..) | LetLocal(..) | Sort(_) | Const(..) | Nat(_) | Str(_) => self,
        }
    }
}

impl Cx {
    #[inline] pub fn n(&self, e: E) -> N { crate::util::deep(); self.nodes[e as usize].n }
    #[inline] pub fn loose(&self, e: E) -> u32 { self.nodes[e as usize].loose }
    /// The highest level of a local in e, 0 if none.
    #[inline] pub fn level(&self, e: E) -> u32 { self.nodes[e as usize].level }
    #[inline]
    pub fn mk(&mut self, n: N) -> E {
        let newest = match n {
            App(a, b) | Lam(a, b) | Pi(a, b) => a.max(b),
            Let(a, b, c) => a.max(b).max(c),
            Proj(_, _, a) => a,
            _ => return self.intern(n),
        };
        let up = self.nodes[newest as usize].up;
        if up == 0 {
            let e = self.fresh(n);
            self.nodes[newest as usize].up = e;
            return e;
        }
        if self.nodes[up as usize].n == n { up } else { self.intern(n) }
    }
    fn intern(&mut self, n: N) -> E {
        if self.filled * 2 >= self.table.len() {
            let mut t = vec![0u64; (self.table.len() * 2).max(1024)];
            let mask = t.len() - 1;
            for &s in self.table.iter().filter(|&&s| s != 0) {
                let mut i = (s >> 32) as usize & mask;
                while t[i] != 0 { i = (i + 1) & mask }
                t[i] = s;
            }
            self.table = t;
        }
        let (tag, a, b, c) = match n {
            Var(a) => (0, a, 0, 0), Local(a, b, c) => (1, a, b, c), LetLocal(a, b, c) => (2, a, b, c), Sort(a) => (3, a, 0, 0),
            Const(a, b) => (4, a, b, 0), App(a, b) => (5, a, b, 0), Lam(a, b) => (6, a, b, 0), Pi(a, b) => (7, a, b, 0),
            Let(a, b, c) => (8, a, b, c), Proj(a, b, c) => (9, a, b, c), Nat(a) => (10, a, 0, 0), Str(a) => (11, a, 0, 0),
        };
        let x = ((a as u64) << 32 | b as u64) ^ ((c as u64) << 4 | tag).wrapping_mul(0x9e3779b97f4a7c15);
        let x = x as u128 * 0xf1357aea2e62a9c5;
        let h = ((x >> 64) as u64 ^ x as u64) >> 32;
        let mask = self.table.len() - 1;
        let mut i = h as usize & mask;
        while self.table[i] != 0 {
            let s = self.table[i];
            if s >> 32 == h && self.nodes[(s as u32 - 1) as usize].n == n { return s as u32 - 1 }
            i = (i + 1) & mask;
        }
        let e = self.fresh(n);
        self.table[i] = h << 32 | (e + 1) as u64;
        self.filled += 1;
        e
    }
    #[inline]
    fn fresh(&mut self, n: N) -> E {
        let (mut loose, mut level) = match n { Var(k) => (k + 1, 0), Local(l, ..) | LetLocal(l, ..) => (0, l), _ => (0, 0) };
        n.map(|x, k| {
            let part = &self.nodes[x as usize];
            loose = loose.max(part.loose.saturating_sub(k));
            level = level.max(part.level);
            x
        });
        let e = self.nodes.len();
        if e >= 400_000_000 { crate::fail!("too-large", "{e} nodes") }
        self.nodes.push(Node { n, loose, level, up: 0 });
        e as E
    }
    /// A node made from old, which keeps old's binder name.
    pub fn remk(&mut self, old: E, n: N) -> E {
        let e = self.mk(n);
        if e != old && matches!(n, Lam(..) | Pi(..) | Let(..)) {
            if let Some(&b) = self.binder.get(&old) { self.binder.entry(e).or_insert(b); }
            if !self.named.is_empty() { if let Some(&b) = self.named.get(&old) { self.named.entry(e).or_insert(b); } }
        }
        e
    }
    pub fn local(&mut self, level: u32, ty: E, tag: u32) -> E { self.mk(Local(level, ty, tag)) }
    pub fn let_local(&mut self, level: u32, ty: E, val: E, tag: u32) -> E {
        let n = self.lets.len() as u32;
        let i = *self.lettable.entry((val, tag)).or_insert(n);
        if i == n { self.lets.push((val, tag)) }
        self.mk(LetLocal(level, ty, i))
    }
    pub fn binder_name(&self, b: E) -> Option<Name> { self.named.get(&b).copied().or_else(|| self.binder.get(&b).map(|x| x.0)) }
    /// The bits from 20 on hold a hash of the binder's name.
    pub fn tag(&self, x: E) -> u32 { match self.n(x) { Local(_, _, t) => t & 0xfffff, LetLocal(_, _, i) => self.lets[i as usize].1, _ => unreachable!() } }
    #[inline] pub fn local_type(&self, x: E) -> E { match self.n(x) { Local(_, t, _) | LetLocal(_, t, _) => t, _ => unreachable!() } }
    #[inline] pub fn app(&mut self, f: E, x: E) -> E { self.mk(App(f, x)) }
    #[inline] pub fn apps(&mut self, mut fun: E, args: &[E]) -> E { for &a in args { fun = self.app(fun, a) } fun }
    pub fn konst(&mut self, c: Name, ls: &[L]) -> E { let ls = self.levels(ls); self.mk(Const(c, ls)) }
    pub fn call(&mut self, global: &str, levels: &[L], args: &[E]) -> E { let fun = self.konst(named(global), levels); self.apps(fun, args) }
    #[inline] pub fn head(&self, mut term: E) -> E { loop { match self.n(term) { App(fun, _) => term = fun, _ => return term } } }
    #[inline] pub fn head_const(&self, term: E) -> Option<Name> { let Const(c, _) = self.n(self.head(term)) else { return None }; Some(c) }
    pub fn is(&self, e: E, name: &str) -> bool { self.head_const(e).is_some_and(|c| show(c) == name) }
    pub fn spine(&self, mut term: E) -> (E, Vec<E>) {
        let (top, count) = self.head_n(term);
        let mut args = vec![0; count];
        for slot in args.iter_mut().rev() { let App(fun, arg) = self.n(term) else { unreachable!() }; (*slot, term) = (arg, fun) }
        (top, args)
    }
    pub fn nat(&mut self, n: Big) -> E {
        let k = self.nats.len() as u32;
        let i = *self.nattable.entry(n.clone()).or_insert(k);
        if i == k { self.nats.push(n) }
        self.mk(Nat(i))
    }
    pub fn string(&mut self, s: &str) -> E {
        let k = self.strs.len() as u32;
