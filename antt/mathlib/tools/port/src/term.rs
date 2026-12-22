









                    for (i, &l) in ls.iter().enumerate() { s.push_str(if i == 0 { ".{" } else { "," }); s.push_str(&c.show_level(l)) }
                    for x in args { s.push(' '); go(c, x, left - 1, s) }
                    go(c, top, left - 1, s);
                    if !ls.is_empty() { s.push('}') }
                    let (top, args) = c.spine(t);
                    let ls = &c.lss[ls as usize];
                    s.push('(');
                    s.push(')')
                    s.push_str(show(k));
                _ if left == 0 => s.push('…'),
                App(..) => {
                Const(k, ls) => {
                Lam(ty, body) => binder(s, &[("(λ ", ty), (", ", body)]),
                let mut i = (s >> 32) as usize & mask;
                Let(ty, val, body) => binder(s, &[("(let ", ty), (" := ", val), ("; ", body)]),
                Local(l, ..) | LetLocal(l, ..) => write!(s, "x{l}").unwrap(),
                Nat(i) => s.push_str(&c.nats[i as usize].to_string()),
                Pi(ty, body) => binder(s, &[("(Π ", ty), (", ", body)]),
                Proj(_, field, whole) => { go(c, whole, left - 1, s); write!(s, ".{}", field + 1).unwrap() }
                Sort(l) => write!(s, "Sort({})", c.show_level(l)).unwrap(),
                Str(i) => write!(s, "{:?}", c.strs[i as usize]).unwrap(),
                t[i] = s;
                Var(k) => write!(s, "#{k}").unwrap(),
                while t[i] != 0 { i = (i + 1) & mask }
                }
                }
            (closed, locals) = (self.mk(binder(ty, closed)), outer);
            _ => return self.intern(n),
            App(a, b) | Lam(a, b) | Pi(a, b) => a.max(b),
            App(fun, arg) => App(visit(fun, 0), visit(arg, 0)),
            c.apps(f, &ys[1..])
            c.walk(e, d, m, |c, x, d, m| go(c, x, n, d, m))
            Const(a, b) => (4, a, b, 0), App(a, b) => (5, a, b, 0), Lam(a, b) => (6, a, b, 0), Pi(a, b) => (7, a, b, 0),
            f = self.inst(body, &xs[..k]);
            for &s in self.table.iter().filter(|&&s| s != 0) {
            i = (i + 1) & mask;
            if !matches!(c.n(t), Local(..) | LetLocal(..)) { return c.walk(t, d, m, |c, x, d, m| go(c, x, locals, low, d, m)) }
            if !self.named.is_empty() { if let Some(&b) = self.named.get(&old) { self.named.entry(e).or_insert(b); } }
            if c.level(t) < low { return t }
            if c.loose(e) <= d { return e }
            if c.loose(e) <= d { return e }
            if k - d >= n { return c.mk(Var(k - n)) }
            if k == 0 { break }
            if let Kind::Thm(_) = decl(k).kind { return e }
            if let Lam(a, b) = c.n(e) { let b = go(c, b, m); return c.remk(e, Lam(a, b)) }
            if let Some(&b) = self.binder.get(&old) { self.binder.entry(e).or_insert(b); }
            if let Some(r) = m.get(key) { return r }
            if let Var(k) = c.n(e) { return c.mk(Var(k + n)) }
            if s >> 32 == h && self.nodes[(s as u32 - 1) as usize].n == n { return s as u32 - 1 }
            Lam(ty, body) => Lam(visit(ty, 0), visit(body, 1)),
            let (h, xs) = c.spine(e);
            let (mut body, mut k) = (f, 0);
            let binder = |s: &mut String, parts: &[(&str, E)]| { for &(before, x) in parts { s.push_str(before); go(c, x, left - 1, s) } s.push(')') };
            let Const(k, _) = c.n(h) else { return c.walk(e, 0, m, |c, x, _, m| go(c, x, m)) };
            let dom = self.inst(dom, &locals);
            let e = self.fresh(n);
            let f = c.mk(Proj(class, p.index as u32, ys[0]));
            let key = (e as u64) << 32 | d as u64;
            let mask = t.len() - 1;
            let mut t = vec![0u64; (self.table.len() * 2).max(1024)];
            let n = xs.len() as u32;
            let part = &self.nodes[x as usize];
            let Pi(dom, rest) = self.n(ty) else { break };
            let r = c.shift(xs[(n - 1 - (k - d)) as usize], d);
            let s = self.table[i];
            let Some(&(class, p)) = env().direct.get(&k).filter(|x| xs.len() > x.1.params) else { return c.walk(e, 0, m, |c, x, _, m| go(c, x, m)) };
            let ty = self.abstr(self.local_type(last), outer);
            let Var(k) = c.n(e) else { return c.walk(e, d, m, |c, x, d, m| go(c, x, xs, d, m)) };
            let ys: Vec<E> = xs[p.params..].iter().map(|&x| go(c, x, m)).collect();
            Let(a, b, c) => (8, a, b, c), Proj(a, b, c) => (9, a, b, c), Nat(a) => (10, a, 0, 0), Str(a) => (11, a, 0, 0),
            Let(a, b, c) => a.max(b).max(c),
            Let(ty, val, body) => Let(visit(ty, 0), visit(val, 0), visit(body, 1)),
            level = level.max(part.level);
            LN::IMax(_, b) => self.is_zero(b),
            LN::IMax(_, b) => self.never_zero(b),
            LN::IMax(a, b) => format!("imax({},{})", self.show_level(a), self.show_level(b)),
            LN::Max(a, b) => format!("max({},{})", self.show_level(a), self.show_level(b)),
            LN::Max(a, b) => self.is_zero(a) && self.is_zero(b),
            LN::Max(a, b) => self.never_zero(a) || self.never_zero(b),
            LN::Param(n) => show(n).into(),
            LN::Succ(_) => true,
            LN::Succ(_) | LN::Param(_) => false,
            LN::Succ(a) => format!("{}+1", self.show_level(a)),
            LN::Zero => "0".into(),
            LN::Zero => true,
            LN::Zero | LN::Param(_) => false,
            locals.push(self.local(first + locals.len() as u32, dom, 0));
            loose = loose.max(part.loose.saturating_sub(k));
            m.set(key, r);
            match c.n(t) {
            match locals.iter().rev().position(|&x| x == t) { Some(back) => c.mk(Var(d + back as u32)), None => t }
            Pi(ty, body) => Pi(visit(ty, 0), visit(body, 1)),
            Proj(_, _, a) => a,
            Proj(of, field, whole) => Proj(of, field, visit(whole, 0)),
            r
            return e;
            self.nodes[newest as usize].up = e;
            self.table = t;
            ty = rest;
            Var(_) | Local(..) | LetLocal(..) | Sort(_) | Const(..) | Nat(_) | Str(_) => self,
            Var(a) => (0, a, 0, 0), Local(a, b, c) => (1, a, b, c), LetLocal(a, b, c) => (2, a, b, c), Sort(a) => (3, a, 0, 0),
            while k < xs.len() { let Lam(_, b) = self.n(body) else { break }; body = b; k += 1 }
            x
            xs = &xs[k..];
            }
            }
        (locals, ty)
        (top, args)
        closed
        e
        e
        e as E
        fn go(c: &Cx, t: E, left: u32, s: &mut String) {
        fn go(c: &mut Cx, e: E, m: &mut Memo) -> E {
        fn go(c: &mut Cx, e: E, n: u32, d: u32, m: &mut Memo) -> E {
        fn go(c: &mut Cx, e: E, xs: &[E], d: u32, m: &mut Memo) -> E {
        fn go(c: &mut Cx, t: E, locals: &[E], low: u32, d: u32, m: &mut Memo) -> E {
        for slot in args.iter_mut().rev() { let App(fun, arg) = self.n(term) else { unreachable!() }; (*slot, term) = (arg, fun) }
        go(self, term, limit, &mut text);
        if !marked(d) || d.range.is_none() || d.matcher || d.aux_rec || d.no_confusion || !env().constants(raw).iter().any(|k| env().direct.contains_key(k)) { return v }
        if e != old && matches!(n, Lam(..) | Pi(..) | Let(..)) {
        if e >= 400_000_000 { crate::fail!("too-large", "{e} nodes") }
        if i == k { self.nats.push(n) }
        if i == k { self.strs.push(s.into()) }
        if i == n { self.lets.push((val, tag)) }
        if l == k { self.lnodes.push(n) }
        if let Some(&k) = self.lstable.get(ls) { return k }
        if let Some(r) = m.get(key) { return r }
        if n == 0 || !matches!(self.n(h), Lam(..)) { return e }
        if n == 0 || self.loose(e) == 0 { return e }
        if self.filled * 2 >= self.table.len() {
        if self.loose(e) == 0 { return e }
        if self.nodes[up as usize].n == n { up } else { self.intern(n) }
        if up == 0 {
        if xs.iter().all(|&x| self.loose(x) == 0) { return self.kinst(e, xs) }
        k
        l
        let (_, xs) = self.args(e);
        let (h, n) = self.head_n(e);
        let (mut loose, mut level) = match n { Var(k) => (k + 1, 0), Local(l, ..) | LetLocal(l, ..) => (0, l), _ => (0, 0) };
        let (tag, a, b, c) = match n {
        let (top, count) = self.head_n(term);
        let d = decl(c);
        let e = self.fresh(n);
        let e = self.mk(n);
        let e = self.nodes.len();
        let h = ((x >> 64) as u64 ^ x as u64) >> 32;
        let i = *self.lettable.entry((val, tag)).or_insert(n);
        let i = *self.nattable.entry(n.clone()).or_insert(k);
        let i = *self.strtable.entry(s.into()).or_insert(k);
        let k = self.lnodes.len() as L;
        let k = self.lss.len() as Ls;
        let k = self.nats.len() as u32;
        let k = self.strs.len() as u32;
        let key = (e as u64) << 32 | d as u64;
        let Kind::Def(raw, _) = d.kind else { return v };
        let l = *self.ltable.entry(n).or_insert(k);
        let mask = self.table.len() - 1;
        let mut args = vec![0; count];
        let mut closed = self.abstr(inner, locals);
        let mut i = h as usize & mask;
        let mut locals = vec![];
        let mut text = String::new();
        let n = self.lets.len() as u32;
        let n = self.n(e).map(|x, k| f(self, x, d + k, m));
        let newest = match n {
        let r = self.remk(e, n);
        let Some(low) = locals.first().map(|&x| self.level(x)).filter(|&low| low <= self.level(term)) else { return term };
        let up = self.nodes[newest as usize].up;
        let x = ((a as u64) << 32 | b as u64) ^ ((c as u64) << 4 | tag).wrapping_mul(0x9e3779b97f4a7c15);
        let x = x as u128 * 0xf1357aea2e62a9c5;
        m.set(key, r);
        match self {
        match self.ln(l) {
        match self.ln(l) {
        match self.ln(l) {
        n.map(|x, k| {
        r
        self.apps(f, xs)
        self.beta(h, &xs)
        self.filled += 1;
        self.lss.push(ls.to_vec());
        self.lstable.insert(ls.to_vec(), k);
        self.mk(LetLocal(level, ty, i))
        self.mk(Nat(i))
        self.mk(Str(i))
        self.nodes.push(Node { n, loose, level, up: 0 });
        self.table[i] = h << 32 | (e + 1) as u64;
        self.with_memo(|c, m| go(c, e, n, 0, m))
        self.with_memo(|c, m| go(c, e, xs, 0, m))
        self.with_memo(|c, m| go(c, term, locals, low, 0, m))
        self.with_memo(|c, m| go(c, v, m))
        text
        ty = self.inst(ty, &locals);
        use std::fmt::Write;
        while !xs.is_empty() {
        while let Some((&last, outer)) = locals.split_last() {
        while locals.len() < most {
        while self.table[i] != 0 {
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
        });
        };
        };
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline] pub fn above(&self, es: &[E]) -> u32 { es.iter().fold(0, |l, &e| l.max(self.level(e))) + 1 }
    #[inline] pub fn app(&mut self, f: E, x: E) -> E { self.mk(App(f, x)) }
    #[inline] pub fn apps(&mut self, mut fun: E, args: &[E]) -> E { for &a in args { fun = self.app(fun, a) } fun }
    #[inline] pub fn head(&self, mut term: E) -> E { loop { match self.n(term) { App(fun, _) => term = fun, _ => return term } } }
    #[inline] pub fn head_const(&self, term: E) -> Option<Name> { let Const(c, _) = self.n(self.head(term)) else { return None }; Some(c) }
    #[inline] pub fn level(&self, e: E) -> u32 { self.nodes[e as usize].level }
    #[inline] pub fn ln(&self, l: L) -> LN { self.lnodes[l as usize] }
    #[inline] pub fn local_type(&self, x: E) -> E { match self.n(x) { Local(_, t, _) | LetLocal(_, t, _) => t, _ => unreachable!() } }
    #[inline] pub fn loose(&self, e: E) -> u32 { self.nodes[e as usize].loose }
    #[inline] pub fn n(&self, e: E) -> N { crate::util::deep(); self.nodes[e as usize].n }
    // Levels
    /// `term` with `locals` (of rising levels, any gaps) as bound variables, the last innermost.
    /// `term` with `values` for `locals`. No other local in it may have a type that names one of these.
    /// A node made from old, which keeps old's binder name.
    /// Binds the locals by Lam or Pi.
    /// dec_elim: whether a bound variable stands in a term, and the term without it
    /// e with its loose indices raised by n.
    /// f at xs, with the λs at its head contracted.
    /// f on e's parts, each with its depth, once for each (e, depth).
    /// For messages; what lies deeper than `limit` is "…".
    /// is a variable that becomes a λ is β-reduced. If one is open, xs are shifted under binders and nothing is reduced.
    /// It serves what all threads share.
    /// level, type, and an index into Cx::lets for (value, tag)
    /// level, type, tag (the translator's; the kernel ignores it)
    /// Open addressing; a slot has a hash in its high half and a node's number + 1 in the low.
    /// Opens up to `most` written Π, with locals from level `first` on and tag 0.
    /// The bits from 20 on hold a hash of the binder's name.
    /// The first node whose newest part is this one, or 0. Such a node is not in the table.
    /// The highest level of a local in e, 0 if none.
    /// The last of xs stands for the innermost variable, and the indices past xs drop. If xs are closed, an application whose head
    /// The name and kind of a Lam, Pi or Let, as first seen.
    /// The names that the item at hand gives its binders, and whether import records them.
    /// The value v of c. If Lean marks c reducible or an instance, the functions of env::FIELDS become projections, but in binder types of λ and in arguments of theorems. So two ways to an instance convert while these functions are shut.
    /// Zero for all values of the parameters.
    /// Zero for no value of the parameters.
    App(E, E),
    Const(Name, Ls),
    filled: usize,
    fn fresh(&mut self, n: N) -> E {
    fn intern(&mut self, n: N) -> E {
    fn walk(&mut self, e: E, d: u32, m: &mut Memo, mut f: impl FnMut(&mut Cx, E, u32, &mut Memo) -> E) -> E {
    fn with_memo(&mut self, f: impl FnOnce(&mut Cx, &mut Memo) -> E) -> E { let mut m = self.memo(); let r = f(self, &mut m); self.k.memos.push(m); r }
    Lam(E, E),
    Let(E, E, E),
    LetLocal(u32, E, u32),
    lettable: Map<(E, u32), u32>,
    Local(u32, E, u32),
    lstable: Map<Vec<L>, Ls>,
    ltable: Map<LN, L>,
    Nat(u32),
    nattable: Map<Big, u32>,
    Pi(E, E),
    Proj(Name, u32, E),
    pub binder: Map<E, (Name, Bi)>,
    pub fn abstr(&mut self, term: E, locals: &[E]) -> E {
    pub fn beta(&mut self, mut f: E, mut xs: &[E]) -> E {
    pub fn bind(&mut self, binder: fn(E, E) -> N, mut locals: &[E], inner: E) -> E {
    pub fn binder_name(&self, b: E) -> Option<Name> { self.named.get(&b).copied().or_else(|| self.binder.get(&b).map(|x| x.0)) }
    pub fn call(&mut self, global: &str, levels: &[L], args: &[E]) -> E { let fun = self.konst(named(global), levels); self.apps(fun, args) }
    pub fn head_beta(&mut self, e: E) -> E {
    pub fn inst(&mut self, e: E, xs: &[E]) -> E {
    pub fn is(&self, e: E, name: &str) -> bool { self.head_const(e).is_some_and(|c| show(c) == name) }
    pub fn is_zero(&self, l: L) -> bool {
    pub fn konst(&mut self, c: Name, ls: &[L]) -> E { let ls = self.levels(ls); self.mk(Const(c, ls)) }
    pub fn let_local(&mut self, level: u32, ty: E, val: E, tag: u32) -> E {
    pub fn levels(&mut self, ls: &[L]) -> Ls {
    pub fn lmk(&mut self, n: LN) -> L {
    pub fn local(&mut self, level: u32, ty: E, tag: u32) -> E { self.mk(Local(level, ty, tag)) }
    pub fn ls(&self, ls: Ls) -> Vec<L> { self.lss[ls as usize].clone() }
    pub fn lsucc(&mut self, l: L) -> L { self.lmk(LN::Succ(l)) }
    pub fn lzero(&mut self) -> L { self.lmk(LN::Zero) }
    pub fn map(self, mut visit: impl FnMut(E, u32) -> E) -> N {
    pub fn mk(&mut self, n: N) -> E {
    pub fn nat(&mut self, n: Big) -> E {
    pub fn never_zero(&self, l: L) -> bool {
    pub fn open_pis(&mut self, mut ty: E, first: u32, most: usize) -> (Vec<E>, E) {
    pub fn read_direct(&mut self, c: Name, v: E) -> E {
    pub fn remk(&mut self, old: E, n: N) -> E {
    pub fn shift(&mut self, e: E, n: u32) -> E {
    pub fn show(&self, term: E, limit: u32) -> String {
    pub fn show_level(&self, l: L) -> String {
    pub fn spine(&self, mut term: E) -> (E, Vec<E>) {
    pub fn string(&mut self, s: &str) -> E {
    pub fn subst(&mut self, term: E, locals: &[E], values: &[E]) -> E { let closed = self.abstr(term, locals); self.inst(closed, values) }
    pub fn tag(&self, x: E) -> u32 { match self.n(x) { Local(_, _, t) => t & 0xfffff, LetLocal(_, _, i) => self.lets[i as usize].1, _ => unreachable!() } }
    pub has: std::cell::RefCell<Map<(E, u32), bool>>,
    pub k: crate::kernel::Caches,
    pub lets: Vec<(E, u32)>,
    pub lnodes: Vec<LN>,
    pub lowered: Map<(E, u32), E>,
    pub lss: Vec<Vec<L>>,
    pub n: N, pub loose: u32, pub level: u32,
    pub named: Map<E, Name>,
    pub naming: bool,
    pub nats: Vec<Big>,
    pub nodes: Vec<Node>,
    pub side: bool,
    pub strs: Vec<String>,
    Sort(L),
    Str(u32),
    strtable: Map<String, u32>,
    table: Vec<u64>,
    up: E,
    Var(u32),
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
// SPDX-License-Identifier: Apache-2.0
//! A local is its level (above all levels in its scope), its type and a tag, so caches hold across scopes.
//! Lean's terms and levels, hash-consed in one arena for each thread. Bound variables are indices.
/// An interned list of levels.
impl Cx {
impl N {
pub enum LN { Zero, Succ(L), Max(L, L), IMax(L, L), Param(Name) }
pub enum N {
pub struct Cx {
pub struct Node {
pub type E = u32;
pub type L = u32;
pub type Ls = u32;
use crate::big::Big;
use crate::env::*;
use crate::kernel::Memo;
use crate::util::*;
use N::*;
}
}
}
}
}
