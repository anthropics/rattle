




                    else { l.inner.push(x); let b = self.lift(b, false, l); l.inner.pop(); b };
                // what the text leaves out stays
                if !l.second { return e }
                l.top = level;
                l.top = old;
                let (a, v) = (part(self, a, l), if v != e { part(self, v, l) } else { e });
                let (h, xs) = self.spine(e);
                let (h, xs) = self.spine(e);
                let (old, level) = (l.top, l.top + GAP);
                let b = if outer { l.size.ctx.push(x); let b = if l.second { self.state(level, b, l) } else { self.lift(b, true, l) }; l.size.ctx.pop(); b }
                let b = self.abstr(b, &[x]);
                let b = self.abstr(b, &[x]);
                let b = self.kinst(b, &[x]);
                let b = self.kinst(b, &[x]);
                let b = self.pruned(b, None, st);
                let h = part(self, h, l);
                let h = self.pruned(h, None, st);
                let modes = if let (Const(c, _), false) = (self.n(h), outer) { env().binders(decl(c).ty) } else { vec![] };
                let v = if let Let(_, v, _) = self.n(e) { Some(if self.is_proof(v) { self.pruned(v, Some(a), st) } else { v }) } else { None };
                let v = if let Let(_, v, _) = self.n(e) { v } else { e };
                let x = if v != e && !self.is_proof(v) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                let x = match v { Some(v) if !self.is_proof(v) => self.let_local(level, a, v, 0), _ => self.local(level, a, 0) };
                let xs: Vec<E> = xs.iter().enumerate().map(|(i, &x)| if modes.get(i).is_some_and(|m| m.1 != Bi::Explicit) && self.is_proof(x) { x } else { part(self, x, l) }).collect();
                let ys: Vec<E> = xs.iter().map(|&x| if self.is_proof(x) { self.pruned(x, None, st) } else { x }).collect();
                self.apps(h, &xs)
                self.apps(h, &ys)
                self.assume(x, st);
                self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                self.remk(e, match v { Some(v) => Let(a, v, b), None => Lam(a, b) })
                st.ctx.pop();
                st.ctx.push(x);
            ("Eq", 3) if self.cheaply(xs[1], xs[2], STEPS) => Some(self.call("Eq.refl", &ls, &xs[..2])),
            ("HEq", 4) if self.cheaply(xs[0], xs[2], STEPS) && self.cheaply(xs[1], xs[3], STEPS) => Some(self.call("HEq.refl", &ls, &xs[..2])),
            ("Iff", 2) if self.cheaply(xs[0], xs[1], STEPS) => Some(self.call("Iff.refl", &[], &xs[..1])),
            _ => None,
            _ => {
            _ => {
            _ if !seen.insert(a) => n += 3,
            AN::Global(g, _) => n += o.text(g).len() + 1,
            AN::Named(f, ..) => todo.push(f),
            AN::Raw(t, _) => { n += o.text(t).len(); o.parts(o.n(a), |x| todo.push(x)); }
            AN::Var(_) | AN::Nat(_) => n += 3,
            else { known(self, st, e).or_else(|| self.by_rfl(p)) };
            for x in l.inner.clone().into_iter().rev() { if users.clone().iter().any(|&u| self.abstr(u, &[x]) != u) { xs.insert(0, x); users.push(self.local_type(x)) } }
            if !l.second { *l.count.entry(g).or_default() += 1; return e }
            if !self.in_scope(g, &l.size) { continue }
            if b != r { r = self.mk(Let(p, v, b)); if let Some(&n) = env().ids.get("h") { self.named.entry(r).or_insert(n); } }
            if l.fuel == 0 || !if outer { &mut l.met } else { &mut l.seen }.insert(e) { return e }
            if let Local(..) | LetLocal(..) = self.n(e) { if !st.ctx.contains(&e) { return false } } else { self.n(e).map(|x, _| { todo.push(x); x }); }
            if self.level(e) == 0 || !seen.insert(e) { continue }
            if self.tree(e, &mut l.size) < 10 || self.head_const(p).is_some_and(|c| decl(c).class) { return e }
            if xs.iter().any(|&x| matches!(self.n(x), LetLocal(..))) { return e }
            known(self, st, r).unwrap_or(r)
            l.done.clear();
            l.fuel -= 1
            l.given.insert(g, h);
            l.given.remove(&g);
            Lam(a, b) | Let(a, _, b) => {
            Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
            let (mut xs, mut users) = (vec![], vec![e]);
            let (p, v) = (self.infer(g), self.lift(g, true, l));
            let b = self.abstr(r, &[h]);
            let g = self.bind(Lam, &xs, e);
            let h = self.local(level + 1 + made.len() as u32, p, 0);
            let p = self.infer(e);
            let p = self.lift(p, false, l);
            let r = self.pruned_parts(e, st);
            made.push((g, h, p, v))
            Proj(s, i, x) => if self.is_proof(x) { let x = self.pruned(x, None, st); self.mk(Proj(s, i, x)) } else { e },
            Proj(s, i, x) => { let x = part(self, x, l); self.mk(Proj(s, i, x)) }
            return match l.given.get(&g) { Some(&h) => self.apps(h, &xs), None => e };
            x => { n += 1; o.parts(x, |x| if x != NONE { todo.push(x) }); }
            }
            }
            }
            }
        (l.second, l.top) = (true, base);
        deep();
        deep();
        for (g, h, p, v) in made.into_iter().rev() {
        for g in gs { let v = l.at.entry(self.level(g).max(base)).or_default(); if v.len() + 1 < GAP as usize { v.push(g) } }
        for g in l.at.get(&level).cloned().unwrap_or_default() {
        gs.sort_by_cached_key(|&g| (self.tree(g, &mut l.size), g));
        if !matches!(self.n(e), App(..) | Lam(..) | Let(..) | Proj(..)) { return e }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return 1 }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if !outer && self.is_proof(e) {
        if gs.is_empty() { return e }
        if l.fuel == 0 { return e }
        if l.second { if let Some(&r) = l.done.get(&(e, outer)) { return r } } else {
        if l.second { l.done.insert((e, outer), r); }
        if let Local(_, a, _) = t.cx.n(e) { st.ctx.push(e); todo.push(a) } else { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
        if let Some(&n) = st.size.get(&e) { return n }
        if let Some(&r) = st.done.get(&e) { if self.in_scope(r, st) { return r } }
        if q == b { crate::fail!("prune", "no case analysis through equations") }
        if q == p && t.l.dec.lift == 1 { crate::fail!("prune", "nothing to lift") }
        if self.tree(e, &mut l.size) < 400 { return e }
        if st.known.get(&p).copied().is_none_or(|q| !self.in_scope(q, st) || self.tree(r, st) < self.tree(q, st)) { st.known.insert(p, r); }
        if t.cx.level(e) == 0 || !seen.insert(e) { continue }
        l.done.clear();
        l.size.ctx = ctx.to_vec();
        let (h, xs) = self.spine(p);
        let (mut todo, mut seen) = (vec![e], Set::default());
        let base = ctx.last().map_or(0, |&x| self.level(x)).max(self.level(e));
        let Const(c, ls) = self.n(h) else { return None };
        let known = |c: &mut Cx, st: &mut St, than: E| st.known.get(&p).copied().filter(|&q| c.tree(q, st) < c.tree(than, st) && c.in_scope(q, st));
        let level = st.ctx.last().map_or(0, |&x| self.level(x)).max(self.level(e)) + 1;
        let ls = self.ls(ls);
        let mut gs: Vec<E> = l.count.iter().filter(|x| *x.1 > 1).map(|x| *x.0).collect();
        let mut l = Lift { fuel: 3_000_000, top: base, ..Lift::default() };
        let mut made = vec![];
        let mut n = 1u32;
        let mut r = self.lift(e, true, l);
        let p = match want { Some(p) => p, None => self.infer(e) };
        let p = self.head_beta(p);
        let part = |c: &mut Cx, x: E, l: &mut Lift| { let o = outer && c.is_proof(x); if outer && !o && !l.second { l.seen.clear() } c.lift(x, o, l) };
        let q = cx.bounded(300_000, |c| c.direct_proof(b, &st.ctx, names)).unwrap_or(b);
        let q = cx.lifted(p, &st.ctx);
        let quick = if matches!(self.head_const(e).map(show), Some("Eq.refl" | "rfl" | "Iff.refl" | "Iff.rfl" | "HEq.refl" | "HEq.rfl")) { Some(e) }
        let r = match self.n(e) {
        let r = quick.unwrap_or_else(|| {
        match (show(c), xs.len()) {
        match o.n(a) {
        match self.n(e) {
        n
        q
        r
        r
        r
        return q;
        self.lift(e, true, &mut l);
        self.n(e).map(|x, _| { n = n.saturating_add(self.tree(x, st)); x });
        self.state(base, e, &mut l)
        st.done.insert(e, r);
        st.size.insert(e, n);
        true
        while let Some(e) = todo.pop() {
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
    /// e is a proof; want: its statement where it stands.
    /// outer: e is a part of the proof itself, not of data.
    /// rfl, if p is an equation whose sides convert.
    /// The body e, behind the proofs that stand at this level.
    at: Map<u32, Vec<E>>, given: Map<E, E>, done: Map<(E, bool), E>, second: bool }
    fn assume(&mut self, x: E, st: &mut St) { if self.is_proof(x) { let p = self.local_type(x); st.known.insert(p, x); } }
    fn by_rfl(&mut self, p: E) -> Option<E> {
    fn in_scope(&self, e: E, st: &St) -> bool {
    fn lift(&mut self, e: E, outer: bool, l: &mut Lift) -> E {
    fn lifted(&mut self, e: E, ctx: &[E]) -> E {
    fn pruned(&mut self, e: E, want: Option<E>, st: &mut St) -> E {
    fn pruned_parts(&mut self, e: E, st: &mut St) -> E {
    fn state(&mut self, level: u32, e: E, l: &mut Lift) -> E {
    fn tree(&self, e: E, st: &mut St) -> u32 {
    for x in st.ctx.clone() { cx.assume(x, &mut st) }
    if t.l.dec.lift > 0 {
    if t.l.dec.whole { return b }
    inner: Vec<E>, top: u32, count: Map<E, u32>, seen: Set<E>, met: Set<E>, fuel: u32, /// second pass: by the level of the last variable; and the names given
    known: Map<E, E> }
    let (mut todo, mut seen) = (vec![b, r], Set::default());
    let (mut todo, mut seen, mut n) = (vec![a], Set::default(), line.iter().map(|x| x.len() + 1).sum::<usize>());
    let allow = t.l.dec.opened.clone();
    let b = if t.l.dec.lift != 2 { b } else {
    let cx = &mut t.cx;
    let mut st = St::default();
    let names = st.ctx.iter().filter_map(|x| Some((*x, *t.l.hints.get(x)?))).collect();
    let p = match t.l.dec.before { Some((x, p)) if x == b => p, _ => cx.pruned(b, Some(r), &mut st) };
    n
    p
    st.ctx.sort_by_key(|&x| t.cx.level(x));
    t.cx.allow(allow);
    t.l.dec.before = Some((b, p));
    t.l.dec.pruned = p != b;
    while let Some(a) = todo.pop() {
    while let Some(e) = todo.pop() {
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
    };
#[derive(Default)]
#[derive(Default)]
// A proof that stands in data at several places is stated once, over the variables that the data bind.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lean's proof, made smaller by the kernel before it is decompiled: an equation whose sides convert is rfl, and what a hypothesis
//! or a smaller proof already states is taken from there.
/// About the length of the text: what stands in braces is left out.
/// b proves r.
const GAP: u32 = 64;
const STEPS: u64 = 1500;
impl Cx {
impl Cx {
pub fn prune(t: &mut Tr, b: E, r: E) -> E {
pub fn weight(o: &Out, a: A, line: &[String]) -> usize {
struct Lift { size: St, /// the variables that data bind
struct St { done: Map<E, E>, size: Map<E, u32>, ctx: Vec<E>, /// by statement: the smallest proof so far
use crate::env::*;
use crate::out::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
}
}
}
}
