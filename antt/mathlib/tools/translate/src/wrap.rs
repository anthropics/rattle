// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shortens a translated proof before it is printed. Where the proof calls one theorem at least three times at the same types and instances,
//! the calls go through one λ over the arguments that follow, up to the last implicit one. The printer can then bind the λ once.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::Arc;

/// The theorem c at `first`, its arguments up to the last type or instance. After them come `more` arguments, up to the last implicit one.
#[derive(Clone)]
struct Call { c: Name, ls: Ls, sig: Arc<Sig>, first: Vec<E>, more: usize }
/// The calls seen so far, by the translation of c at `first`.
#[derive(Default)]
pub struct Calls(Map<A, Call>);

impl Tr {
    /// Notes the call f, the translation of the theorem c at the arguments xs.
    pub fn called(&mut self, mut f: A, c: Name, ls: Ls, sig: &Arc<Sig>, xs: &[E]) {
        let n = xs.len().min(sig.params.len());
        let k = sig.params[..n].iter().rposition(|p| p.mode == Mode::Inst || matches!(p.kind, PK::Type { .. })).map_or(0, |k| k + 1);
        let Some(j) = sig.params[k..n].iter().rposition(|p| p.mode != Mode::Explicit) else { return };
        for _ in k..n { let (AN::App(g, _) | AN::Named(g, ..)) = self.l.o.n(f) else { return }; f = g }
        self.l.calls.0.entry(f).or_insert_with(|| Call { c, ls, sig: sig.clone(), first: xs[..k].to_vec(), more: j + 1 });
    }
    /// The key and the `more` arguments, if a is a noted call that ends at its last implicit argument.
    fn call_at(&self, a: A) -> Option<(A, Vec<A>)> {
        if !matches!(self.l.o.n(a), AN::Named(..)) { return None }
        let (mut f, mut xs) = (a, vec![]);
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.l.o.n(f) {
            xs.push(x);
            f = g;
            if let Some(call) = self.l.calls.0.get(&f) { xs.reverse(); return (call.more == xs.len()).then_some((f, xs)) }
        }
        None
    }
    /// The λ for a key. None if a binder's type has no translation, or mentions a variable that the call itself doesn't.
    fn wrapper(&mut self, head: A) -> Option<A> {
        let Call { c, ls, sig, first: mut xs, more: n } = self.l.calls.0[&head].clone();
        let (k, m) = (xs.len(), self.cx.mark());
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..k { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let (mut f, mut bs) = (head, vec![]);
        for p in &sig.params[k..k + n] {
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let d = self.cx.inst(d, &xs);
