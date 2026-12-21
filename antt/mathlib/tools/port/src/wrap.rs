// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A theorem that one proof calls often at the same types and instances is bound once, as a function of its other implicit arguments.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::Arc;

/// By the term of the head at its first arguments: the constant, these arguments, and how many follow up to the last implicit one.
#[derive(Default)]
pub struct Calls(Map<A, (Name, Ls, Arc<Sig>, Vec<E>, usize)>);

impl Tr {
    /// f is the theorem c at the arguments xs of its telescope.
    pub fn called(&mut self, mut f: A, c: Name, ls: Ls, sig: &Arc<Sig>, xs: &[E]) {
        if self.l.dec.on { return }
        let n = xs.len().min(sig.params.len());
        let k = sig.params[..n].iter().rposition(|p| p.mode == Mode::Inst || matches!(p.kind, PK::Type { .. })).map_or(0, |k| k + 1);
        let Some(j) = sig.params[k..n].iter().rposition(|p| p.mode != Mode::Explicit) else { return };
        for _ in k..n { let (AN::App(g, _) | AN::Named(g, ..)) = self.l.o.n(f) else { return }; f = g }
        self.l.calls.0.entry(f).or_insert_with(|| (c, ls, sig.clone(), xs[..k].to_vec(), j + 1));
    }
    /// The head and the arguments, if a is such a call up to its last implicit argument.
    fn call_at(&self, a: A) -> Option<(A, Vec<A>)> {
        if !matches!(self.l.o.n(a), AN::Named(..)) { return None }
        let (mut f, mut xs) = (a, vec![]);
        while let AN::App(g, x) | AN::Named(g, _, _, x) = self.l.o.n(f) {
            xs.push(x);
            f = g;
            if let Some(e) = self.l.calls.0.get(&f) { xs.reverse(); return (e.4 == xs.len()).then_some((f, xs)) }
        }
        None
    }
    fn wrapper(&mut self, head: A) -> Option<A> {
        let (c, ls, sig, mut xs, n) = self.l.calls.0[&head].clone();
        let (k, m) = (xs.len(), self.cx.mark());
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..k { let Pi(_, b) = self.cx.n(t) else { unreachable!() }; t = b }
        let (mut f, mut bs) = (head, vec![]);
        for p in &sig.params[k..k + n] {
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let d = self.cx.inst(d, &xs);
