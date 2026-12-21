// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Twins. The twin c.nat of a definition c computes by antt's native operations on ℕ, which are fast on numerals of any size and stuck
//! on all other terms. env.rs declares the twins. This file makes their types and values for the kernel, and moves terms onto twins
//! for paths.rs, which does that where Lean computes on large numerals.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;

/// The base has the twins of these. kernel.rs pairs them with its operations in this order.
pub const OPS: [&str; 8] = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.shiftLeft", "Nat.shiftRight", "Nat.beq", "Nat.ble"];
#[derive(Default)]
pub struct Memo {
    reaches: Map<E, bool>, images: Map<(E, E), bool>, usable: Map<(Name, Ls), bool>,
    /// The results of onto_twins, by term and inline.
    done: Map<(E, bool), E>,
    /// An open head that has no twin, and the function over twins that stands for it.
    pub heads: Set<(E, E)>,
    /// Such a function is being made: open heads are unfolded in place.
    inline: bool,
    /// In twin_term: the definitions that may move or unfold, and the results for this set.
    only: Option<Set<Name>>, done_only: Map<(E, bool), E>,
}

impl Cx {
    /// Runs f in mode 0, with eager and minimize off, and drops its trace.
    fn twin_quiet(&mut self, f: impl FnOnce(&mut Cx) -> E) -> E {
        let old = (self.mark(), std::mem::take(&mut self.k.eager), std::mem::take(&mut self.k.minimize));
        let r = self.in_mode(0, f);
        self.drop_to(old.0);
        (self.k.eager, self.k.minimize) = (old.1, old.2);
        r
    }
    /// The statement c = c.nat, or its proof by Eq.refl.
    pub(crate) fn twin_eq(&mut self, c: Name, ls: Ls, statement: bool) -> E {
        let t = self.const_type(c, ls);
        let (u, a, b) = (self.sort_of(t), self.mk(Const(c, ls)), self.mk(Const(env().twin[&c].0, ls)));
        if statement { self.call("Eq", &[u], &[t, a, b]) } else { self.call("Eq.refl", &[u], &[t, a]) }
    }
    /// The value of c.nat, which is c's value over twins. For one of OPS, whose twin the base defines, it is c itself.
    pub(crate) fn twin_value(&mut self, c: Name, ls: Ls) -> E {
        let f = self.mk(Const(c, ls));
        if ci(c).op.by_clauses() { return f }
        let (only, inline) = (self.k.twins.only.take(), std::mem::take(&mut self.k.twins.inline));
        let r = self.twin_quiet(|cx| { let (v, t) = (cx.value(f).0, cx.const_type(c, ls)); cx.onto_twins_at(v, t) });
        (self.k.twins.only, self.k.twins.inline) = (only, inline);
        r
    }
    /// The body v of c, over twins if c's name ends in _cert: a check that proofs by reflection run on closed terms.
    pub(crate) fn checks_natively(&mut self, c: Name, ls: Ls, v: E) -> E {
        if !show(c).ends_with("_cert") || !env().modules[decl(c).module as usize].name.starts_with("Init.") || !env().twin.contains_key(&c) { return v }
        let (only, inline, mode) = (self.k.twins.only.take(), std::mem::take(&mut self.k.twins.inline), self.k.mode);
        let r = self.twin_quiet(|cx| {
            let t = cx.const_type(c, ls);
            let (w, m) = (cx.onto_twins_at(v, t), cx.mark());
            if attempt(|| { cx.check_against(w, t); let t = cx.take(m); !cx.is_hard(t) }).unwrap_or(false) { w } else { v }
        });
        (self.k.twins.only, self.k.twins.inline, self.k.mode) = (only, inline, mode);
        if r != v { crate::decast::note(c, "body: native arithmetic") }
        r
    }
    /// e over the twins of the definitions that the trace t unfolds.
    pub fn twin_term(&mut self, e: E, t: T) -> E {
        self.k.twins.only = Some(self.needs(t).unfold.iter().filter_map(|&c| self.head_const(c)).collect());
        self.k.twins.done_only.clear();
        let r = attempt(|| self.twin_quiet(|c| c.onto_twins(e)));
        (self.k.twins.only, self.k.twins.inline) = (None, false);
        r.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f)))
    }
    fn wanted(&self, c: Name) -> bool { self.k.twins.only.as_ref().is_none_or(|o| o.contains(&c)) }
    fn unfolds_in_place(&self, c: Name) -> bool {
        ci(c).kind == CK::Def && ci(c).marked && ci(c).op == Op::None && self.wanted(c) && !env().twin.contains_key(&c)
    }
    /// e with the original for each twin.
    fn untwin(&mut self, e: E) -> E {
        fn go(c: &mut Cx, e: E, seen: &mut Map<E, E>) -> E {
            if let Const(k, ls) = c.n(e) { return match env().twinned.get(&k) { Some(&o) if ci(k).kind == CK::Def => c.mk(Const(o, ls)), _ => e } }
            if let Some(&r) = seen.get(&e) { return r }
            let n = c.n(e).map(|x, _| go(c, x, seen));
            let r = c.remk(e, n);
            seen.insert(e, r);
            r
        }
        go(self, e, &mut Map::default())
    }
    /// Whether e names a definition that leads to one of OPS.
    fn reaches(&mut self, e: E) -> bool {
        match self.n(e) {
            Const(c, _) => env().reach[c as usize],
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
                if let Some(&r) = self.k.twins.reaches.get(&e) { return r }
                let mut r = false;
                self.n(e).map(|x, _| { r = r || self.reaches(x); x });
                self.k.twins.reaches.insert(e, r);
                r
            }
            _ => false,
        }
    }
    /// Whether e is a type or a family of types, and not of propositions.
    fn is_type_family(&mut self, e: E) -> bool {
        let mut t = self.infer(e);
        loop {
            t = self.whnf(t);
            match self.n(t) {
                Sort(l) => return !self.is_zero(l),
                Pi(a, b) => { let x = self.local(self.level(t) + 1, a, 0); t = self.kinst(b, &[x]) }
                _ => return false,
            }
        }
    }
    fn soft_eq(&mut self, a: E, b: E) -> bool { a == b || self.bounded(200_000, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true) }
    /// The twin of c, if c is one of OPS, or if the twin's value differs from c's and checks with no hard step.
    fn twin_const(&mut self, c: Name, ls: Ls) -> Option<E> {
        if !self.wanted(c) { return None }
        let t = self.mk(Const(env().twin.get(&c)?.0, ls));
        if ci(c).op.by_clauses() { return Some(t) }
        let usable = match self.k.twins.usable.get(&(c, ls)) { Some(&m) => m, None => {
            let (f, v) = (self.mk(Const(c, ls)), self.value(t).0);
            let (ty, old) = (self.const_type(c, ls), self.mark());
            let m = self.value(f).0 != v && attempt(|| { self.check_against(v, ty); let t = self.take(old); !self.is_hard(t) }).unwrap_or(false);
            self.drop_to(old);
            self.k.mode = 0;
            self.k.twins.usable.insert((c, ls), m);
            m
        } };
        usable.then_some(t)
    }
    /// x as a constructor's application, by unfolding open definitions that have no twin.
    fn as_ctor_app(&mut self, mut x: E) -> Option<E> {
        loop {
            x = self.whc(x, true);
            let h = self.head(x);
            match self.n(h) {
                Const(c, _) if ci(c).kind == CK::Ctor => return Some(x),
                Const(c, _) if self.unfolds_in_place(c) => x = self.unfold(x, h),
                Proj(_, i, y) => { let y = self.as_ctor_app(y)?; let f = self.field_of(y, i)?; let xs = self.spine(x).1; x = self.kbeta(f, &xs) }
                _ => return None,
            }
        }
    }
    /// e over twins. Proofs and types stay as they are.
    fn onto_twins(&mut self, e: E) -> E {
        if !self.reaches(e) { return e }
        let (only, key) = (self.k.twins.only.is_some(), (e, self.k.twins.inline));
        if let Some(&r) = if only { &self.k.twins.done_only } else { &self.k.twins.done }.get(&key) { return r }
        deep();
        let r = if self.is_proof(e) || self.is_type_family(e) { e } else { self.onto_twins_new(e) };
        if only { &mut self.k.twins.done_only } else { &mut self.k.twins.done }.insert(key, r);
        r
    }
