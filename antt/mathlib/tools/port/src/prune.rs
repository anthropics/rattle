// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lean's proof, made smaller by the kernel before it is decompiled: an equation whose sides convert is rfl, and what a hypothesis
//! or a smaller proof already states is taken from there.
use crate::env::*;
use crate::out::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

const STEPS: u64 = 1500;
#[derive(Default)]
struct St { done: Map<E, E>, size: Map<E, u32>, ctx: Vec<E>, /// by statement: the smallest proof so far
    known: Map<E, E> }

/// b proves r.
pub fn prune(t: &mut Tr, b: E, r: E) -> E {
    if t.l.dec.whole { return b }
    let allow = t.l.dec.opened.clone();
    t.cx.allow(allow);
    let mut st = St::default();
    let (mut todo, mut seen) = (vec![b, r], Set::default());
    while let Some(e) = todo.pop() {
        if t.cx.level(e) == 0 || !seen.insert(e) { continue }
        if let Local(_, a, _) = t.cx.n(e) { st.ctx.push(e); todo.push(a) } else { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    st.ctx.sort_by_key(|&x| t.cx.level(x));
    let names = st.ctx.iter().filter_map(|x| Some((*x, *t.l.hints.get(x)?))).collect();
    let cx = &mut t.cx;
    for x in st.ctx.clone() { cx.assume(x, &mut st) }
    let b = if t.l.dec.lift != 2 { b } else {
        let q = cx.bounded(300_000, |c| c.direct_proof(b, &st.ctx, names)).unwrap_or(b);
        if q == b { crate::fail!("prune", "no case analysis through equations") }
        q
    };
    let p = match t.l.dec.before { Some((x, p)) if x == b => p, _ => cx.pruned(b, Some(r), &mut st) };
    t.l.dec.before = Some((b, p));
    if t.l.dec.lift > 0 {
        let q = cx.lifted(p, &st.ctx);
        if q == p && t.l.dec.lift == 1 { crate::fail!("prune", "nothing to lift") }
        return q;
    }
    t.l.dec.pruned = p != b;
    p
}
/// About the length of the text: what stands in braces is left out.
pub fn weight(o: &Out, a: A, line: &[String]) -> usize {
    let (mut todo, mut seen, mut n) = (vec![a], Set::default(), line.iter().map(|x| x.len() + 1).sum::<usize>());
    while let Some(a) = todo.pop() {
        match o.n(a) {
            AN::Global(g, _) => n += o.text(g).len() + 1,
            AN::Var(_) | AN::Nat(_) => n += 3,
            _ if !seen.insert(a) => n += 3,
            AN::Named(f, ..) => todo.push(f),
            AN::Raw(t, _) => { n += o.text(t).len(); o.parts(o.n(a), |x| todo.push(x)); }
            x => { n += 1; o.parts(x, |x| if x != NONE { todo.push(x) }); }
        }
    }
    n
}
impl Cx {
    fn tree(&self, e: E, st: &mut St) -> u32 {
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return 1 }
        if let Some(&n) = st.size.get(&e) { return n }
        let mut n = 1u32;
        self.n(e).map(|x, _| { n = n.saturating_add(self.tree(x, st)); x });
        st.size.insert(e, n);
        n
    }
    fn assume(&mut self, x: E, st: &mut St) { if self.is_proof(x) { let p = self.local_type(x); st.known.insert(p, x); } }
    fn in_scope(&self, e: E, st: &St) -> bool {
        let (mut todo, mut seen) = (vec![e], Set::default());
        while let Some(e) = todo.pop() {
            if self.level(e) == 0 || !seen.insert(e) { continue }
            if let Local(..) | LetLocal(..) = self.n(e) { if !st.ctx.contains(&e) { return false } } else { self.n(e).map(|x, _| { todo.push(x); x }); }
        }
        true
    }
    /// rfl, if p is an equation whose sides convert.
    fn by_rfl(&mut self, p: E) -> Option<E> {
        let (h, xs) = self.spine(p);
        let Const(c, ls) = self.n(h) else { return None };
        let ls = self.ls(ls);
        match (show(c), xs.len()) {
            ("Eq", 3) if self.cheaply(xs[1], xs[2], STEPS) => Some(self.call("Eq.refl", &ls, &xs[..2])),
            ("Iff", 2) if self.cheaply(xs[0], xs[1], STEPS) => Some(self.call("Iff.refl", &[], &xs[..1])),
            ("HEq", 4) if self.cheaply(xs[0], xs[2], STEPS) && self.cheaply(xs[1], xs[3], STEPS) => Some(self.call("HEq.refl", &ls, &xs[..2])),
            _ => None,
        }
    }
    /// e is a proof; want: its statement where it stands.
    fn pruned(&mut self, e: E, want: Option<E>, st: &mut St) -> E {
        if !matches!(self.n(e), App(..) | Lam(..) | Let(..) | Proj(..)) { return e }
        if let Some(&r) = st.done.get(&e) { if self.in_scope(r, st) { return r } }
        deep();
        let p = match want { Some(p) => p, None => self.infer(e) };
        let p = self.head_beta(p);
        let known = |c: &mut Cx, st: &mut St, than: E| st.known.get(&p).copied().filter(|&q| c.tree(q, st) < c.tree(than, st) && c.in_scope(q, st));
        let quick = if matches!(self.head_const(e).map(show), Some("Eq.refl" | "rfl" | "Iff.refl" | "Iff.rfl" | "HEq.refl" | "HEq.rfl")) { Some(e) }
            else { known(self, st, e).or_else(|| self.by_rfl(p)) };
        let r = quick.unwrap_or_else(|| {
            let r = self.pruned_parts(e, st);
            known(self, st, r).unwrap_or(r)
        });
        if st.known.get(&p).copied().is_none_or(|q| !self.in_scope(q, st) || self.tree(r, st) < self.tree(q, st)) { st.known.insert(p, r); }
        st.done.insert(e, r);
        r
    }
    fn pruned_parts(&mut self, e: E, st: &mut St) -> E {
        let level = st.ctx.last().map_or(0, |&x| self.level(x)).max(self.level(e)) + 1;
        match self.n(e) {
            Lam(a, b) | Let(a, _, b) => {
