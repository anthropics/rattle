


                else { let n = o.map(o.n(a), &mut |o, x| go(o, x, calls, done)); o.mk(n) };
                if !seen.insert(a) { continue }
                if let (Some(v), false) = (self.l.o.parts(n, |x| todo.push(x)), matches!(n, AN::Var(_))) { known.insert(v); }
                let n = self.l.o.n(a);
            bs.push((v, attempt(|| self.local_ty(x, false)).ok()));
            deep();
            done.insert(a, r);
            f = g;
            f = self.l.o.named(f, p.mode, &p.name, xv);
            if !seen.insert(a) { continue }
            if let Some(&r) = done.get(&a) { return r }
            if let Some((h, _)) = self.call_at(a) { let n = count.entry(h).or_default(); *n += 1; if *n == 3 { order.push(h) } }
            if let Some(call) = self.l.calls.0.get(&f) { xs.reverse(); return (call.more == xs.len()).then_some((f, xs)) }
            let (v, xv) = (self.v(x, false), self.var(x, false));
            let d = self.cx.inst(d, &xs);
            let mut seen = Set::default();
            let mut todo = tys.clone();
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let r = if let Some((w, xs)) = calls.get(&a) { xs.iter().fold(*w, |f, &x| { let x = go(o, x, calls, done); o.app(f, x) }) }
            let x = self.fresh(t, d, if let PK::Proof(s) = p.kind { proof_tag(s) } else { DATA }, &xs);
            r
            self.l.o.parts(self.l.o.n(a), |x| todo.push(x));
            self.l.o.variables(&tys).is_subset(&known)
            t = b;
            while let Some(a) = todo.pop() {
            xs.push(x);
            xs.push(x);
            }
        fn go(o: &mut Out, a: A, calls: &Map<A, (A, Vec<A>)>, done: &mut Map<A, A>) -> A {
        for (a, b) in done { self.has_as(a, b) }
        for _ in 0..k { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        for _ in k..n { let (AN::App(g, _) | AN::Named(g, ..)) = self.l.o.n(f) else { return }; f = g }
        for p in &sig.params[k..k + n] {
        if !good { self.cx.drop_to(m); return None }
        if !matches!(self.l.o.n(a), AN::Named(..)) { return None }
        if self.l.calls.0.is_empty() { return r }
        if wrappers.is_empty() { return r }
        let (k, m) = (xs.len(), self.cx.mark());
        let (mut count, mut order, mut seen, mut todo): (Map<A, u32>, _, _, _) = (Map::default(), vec![], Set::default(), vec![r]);
        let (mut f, mut bs) = (head, vec![]);
        let (mut f, mut xs) = (a, vec![]);
        let Call { c, ls, sig, first: mut xs, more: n } = self.l.calls.0[&head].clone();
        let calls: Map<A, (A, Vec<A>)> = seen.iter().filter_map(|&a| { let (h, xs) = self.call_at(a)?; Some((a, (*wrappers.get(&h)?, xs))) }).collect();
        let good = tys.is_some_and(|tys| {
        let k = sig.params[..n].iter().rposition(|p| p.mode == Mode::Inst || matches!(p.kind, PK::Type { .. })).map_or(0, |k| k + 1);
        let mut done = Map::default();
        let mut known = self.l.o.variables(&[f]);
        let mut t = self.cx.const_type(c, ls);
        let n = xs.len().min(sig.params.len());
        let r = go(&mut self.l.o, r, &calls, &mut done);
        let Some(j) = sig.params[k..n].iter().rposition(|p| p.mode != Mode::Explicit) else { return };
        let tys: Option<Vec<A>> = bs.iter().map(|b| b.1).collect();
        let was = std::mem::replace(&mut self.l.in_proof, true);
        let wrappers: Map<A, A> = order.into_iter().filter_map(|h| Some((h, self.wrapper(h)?))).collect();
        None
        r
        self.l.calls.0.entry(f).or_insert_with(|| Call { c, ls, sig: sig.clone(), first: xs[..k].to_vec(), more: j + 1 });
        self.l.in_proof = was;
        Some(bs.iter().rev().fold(f, |r, b| self.l.o.mk(AN::TLam(b.0, b.1.unwrap(), r))))
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.l.o.n(f) {
        while let Some(a) = todo.pop() {
        }
        }
        }
        }
        });
    /// Notes the call f, the translation of the theorem c at the arguments xs.
    /// The key and the `more` arguments, if a is a noted call that ends at its last implicit argument.
    /// The proof r, with its frequent calls through such λs.
    /// The λ for a key. None if a binder's type has no translation, or mentions a variable that the call itself doesn't.
    fn call_at(&self, a: A) -> Option<(A, Vec<A>)> {
    fn wrapper(&mut self, head: A) -> Option<A> {
    pub fn called(&mut self, mut f: A, c: Name, ls: Ls, sig: &Arc<Sig>, xs: &[E]) {
    pub fn wrap(&mut self, r: A) -> A {
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Shortens a translated proof before it is printed. Where the proof calls one theorem at least three times at the same types and instances,
//! the calls go through one λ over the arguments that follow, up to the last implicit one. The printer can then bind the λ once.
/// The calls seen so far, by the translation of c at `first`.
/// The theorem c at `first`, its arguments up to the last type or instance. After them come `more` arguments, up to the last implicit one.
impl Tr {
pub struct Calls(Map<A, Call>);
struct Call { c: Name, ls: Ls, sig: Arc<Sig>, first: Vec<E>, more: usize }
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::Arc;
}
