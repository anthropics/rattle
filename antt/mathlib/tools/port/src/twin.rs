// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Twins: a definition that reaches the operations on ℕ, again over the native ones, which compute at numerals of any size and nowhere else.
use crate::env::*;
use crate::kernel::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;

pub const OPS: [&str; 8] = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.shiftLeft", "Nat.shiftRight", "Nat.beq", "Nat.ble"];
#[derive(Default)]
pub struct Memo { reaches: Map<E, bool>, done: Map<(E, bool), E>,
    /// A head that is open, and the function over twins that stands for it; inside such a function all that is open is unfolded.
    pub heads: Set<(E, E)>, pub names: Map<E, E>, inline: bool, images: Map<(E, E), bool>, moved: Map<(Name, Ls), bool>,
    /// At a use: the definitions that its path unfolds, and the memo for them.
    only: Option<Set<Name>>, here: Map<(E, bool), E> }

impl Cx {
    fn twin_quiet(&mut self, f: impl FnOnce(&mut Cx) -> E) -> E {
        let old = (self.mark(), std::mem::take(&mut self.k.eager), std::mem::take(&mut self.k.minimize));
        let r = self.in_mode(0, f);
        self.drop_to(old.0);
        (self.k.eager, self.k.minimize) = (old.1, old.2);
        r
    }
    /// c = c.nat, or its proof.
    pub(crate) fn twin_eq(&mut self, c: Name, ls: Ls, statement: bool) -> E {
        let t = self.const_type(c, ls);
        let (u, a, b) = (self.sort_of(t), self.mk(Const(c, ls)), self.mk(Const(env().twin[&c].0, ls)));
        if statement { self.call("Eq", &[u], &[t, a, b]) } else { self.call("Eq.refl", &[u], &[t, a]) }
    }
    pub(crate) fn twin_value(&mut self, c: Name, ls: Ls) -> E {
        let f = self.mk(Const(c, ls));
        if ci(c).op != Op::None && ci(c).op <= Op::Ble { return f }
        let (only, inline) = (self.k.twins.only.take(), std::mem::take(&mut self.k.twins.inline));
        let r = self.twin_quiet(|cx| { let (v, t) = (cx.value(f).0, cx.const_type(c, ls)); cx.tw_at(v, t) });
        (self.k.twins.only, self.k.twins.inline) = (only, inline);
        r
    }
    /// e over the twins of the definitions that the trace t unfolds.
    pub fn twin_term(&mut self, e: E, t: T) -> E {
        self.k.twins.only = Some(self.needs(t).unfold.iter().filter_map(|&c| self.head_const(c)).collect());
        self.k.twins.here.clear();
        let r = attempt(|| self.twin_quiet(|c| c.tw(e)));
        (self.k.twins.only, self.k.twins.inline) = (None, false);
        r.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f)))
    }
    fn wanted(&self, c: Name) -> bool { self.k.twins.only.as_ref().is_none_or(|o| o.contains(&c)) }
    /// e with each twin's original for it.
    pub fn untwin(&mut self, e: E) -> E {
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
    fn reaches(&mut self, e: E) -> bool {
        match self.n(e) {
            Const(c, _) => env().reach.get(c as usize).copied().unwrap_or(false),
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
    /// A type, or a family of types, that is no proposition.
    fn is_types(&mut self, e: E) -> bool {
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
    fn softly(&mut self, a: E, b: E) -> bool { a == b || self.bounded(200_000, |c| c.in_mode(SOFT, |c| c.deq(a, b))) == Some(true) }
    /// The twin of c, if its body differs and its data check with no hard step.
    fn twin_const(&mut self, c: Name, ls: Ls) -> Option<E> {
        if !self.wanted(c) { return None }
        let t = self.mk(Const(env().twin.get(&c)?.0, ls));
        if ci(c).op != Op::None && ci(c).op <= Op::Ble { return Some(t) }
        let moved = match self.k.twins.moved.get(&(c, ls)) { Some(&m) => m, None => {
            let (f, v) = (self.mk(Const(c, ls)), self.value(t).0);
            let (ty, old) = (self.const_type(c, ls), (self.mark(), self.k.proofs));
            let m = self.value(f).0 != v && attempt(|| { self.check_against(v, ty); let t = self.take(old.0); !self.is_hard(t) }).unwrap_or(false);
            self.drop_to(old.0);
            (self.k.proofs, self.k.mode) = (old.1, 0);
            self.k.twins.moved.insert((c, ls), m);
            m
        } };
        moved.then_some(t)
    }
    /// x as a constructor's application, by what is unfolded in place.
    fn shown(&mut self, mut x: E) -> Option<E> {
        loop {
            x = self.whc(x, true);
            let h = self.head(x);
            match self.n(h) {
                Const(c, _) if ci(c).kind == CK::Ctor => return Some(x),
                Const(c, _) if ci(c).kind == CK::Def && ci(c).marked && self.wanted(c) && !env().twin.contains_key(&c) && ci(c).op == Op::None && ci(c).clean == 0 => x = self.unfold(x, h),
                Proj(_, i, y) => { let y = self.shown(y)?; let f = self.field_of(y, i)?; let xs = self.spine(x).1; x = self.kbeta(f, &xs) }
                _ => return None,
            }
        }
    }
    fn tw(&mut self, e: E) -> E {
        if !self.reaches(e) { return e }
        let (here, key) = (self.k.twins.only.is_some(), (e, self.k.twins.inline));
        if let Some(&r) = if here { &self.k.twins.here } else { &self.k.twins.done }.get(&key) { return r }
        deep();
        let r = if self.is_proof(e) || self.is_types(e) { e } else { self.tw_new(e) };
        if here { &mut self.k.twins.here } else { &mut self.k.twins.done }.insert(key, r);
        r
    }
    /// s is t with twins for constants, and functions over twins for open heads.
    pub fn twin_image(&mut self, t: E, s: E) -> bool {
        if t == s || self.k.twins.heads.contains(&(t, s)) { return true }
        if let Some(&r) = self.k.twins.images.get(&(t, s)) { return r }
        let r = match (self.n(t), self.n(s)) {
            (Const(c, l), Const(d, k)) => l == k && env().twinned.get(&d) == Some(&c),
            (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) => self.twin_image(a, c) && self.twin_image(b, d),
            (Let(a, v, b), Let(c, u, d)) => self.twin_image(a, c) && self.twin_image(v, u) && self.twin_image(b, d),
            (Proj(_, i, x), Proj(_, j, y)) => i == j && self.twin_image(x, y),
            (App(f, x), App(g, y)) => self.twin_image(x, y) && self.twin_image(f, g),
            _ => false,
        };
        self.k.twins.images.insert((t, s), r);
        r
    }
    /// The function over twins for the open head f, whose unfolding is u.
