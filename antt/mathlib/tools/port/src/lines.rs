// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruences as lines and rewriting as coe: a tree of congrArg, congr, funext and their kin is one term over a dimension.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

#[derive(Clone, Copy, PartialEq, Eq)]
enum K { Arg, Fun, Congr, Refl, Rfl, Id, Imp, ImpL, ImpR, Forall, Funext, Symm, Trans, Mpr, Mp, OfTrue, EqSelf, EqTrue, Propext, Ndrec, Rec, Subst, AndI, ExI, Inl, Inr, IffI }
static KINDS: LazyLock<Map<Name, (K, usize)>> = LazyLock::new(|| {
    if ["Eq.mp", "Eq.mpr", "congrArg", "Eq.refl", "True.intro", "Iff.mp", "Iff.mpr"].iter().any(|s| find(s).is_none()) { return Map::default() }
    [("congrArg", K::Arg, 6), ("congr_arg", K::Arg, 6), ("congrFun", K::Fun, 6), ("congr_fun", K::Fun, 6), ("congrFun'", K::Fun, 6), ("congr", K::Congr, 8),
     ("Eq.refl", K::Refl, 2), ("rfl", K::Rfl, 2), ("id", K::Id, 2), ("implies_congr", K::Imp, 6), ("implies_congr_left", K::ImpL, 4), ("implies_congr_right", K::ImpR, 4),
     ("forall_congr", K::Forall, 4), ("pi_congr", K::Forall, 4), ("funext", K::Funext, 5), ("Eq.symm", K::Symm, 4), ("Eq.trans", K::Trans, 6), ("Eq.mpr", K::Mpr, 4), ("Eq.mp", K::Mp, 4), ("cast", K::Mp, 4),
     ("of_eq_true", K::OfTrue, 2), ("eq_self", K::EqSelf, 2), ("eq_true", K::EqTrue, 2), ("propext", K::Propext, 3), ("Eq.ndrec", K::Ndrec, 6), ("Eq.rec", K::Rec, 6), ("Eq.subst", K::Subst, 6),
     ("And.intro", K::AndI, 4), ("Iff.intro", K::IffI, 4), ("Exists.intro", K::ExI, 4), ("Or.inl", K::Inl, 3), ("Or.inr", K::Inr, 3)]
        .iter().filter_map(|&(s, k, n)| Some((find(s)?, (k, n)))).collect()
});

/// A proof with this head is best checked against a type.
pub fn checked(c: Name) -> bool { KINDS.get(&c).is_some_and(|r| matches!(r.0, K::Arg | K::Fun | K::Congr | K::Refl | K::Rfl | K::Imp | K::ImpL | K::ImpR | K::Forall | K::Funext | K::AndI | K::ExI | K::Inl | K::Inr | K::IffI)) }
/// n is the number of parameters. A pair: the places of the two parameters, that of the premise that equates them, and whether another parameter's type names the first.
pub struct Congr { n: usize, pairs: Vec<(usize, usize, Option<usize>, bool)> }
/// What is left to antt is written out as a tree: so many nodes at most.
const SHORT: u32 = 200;
/// What antt fills in costs its kernel more than what is written, so a text that nobody reads leaves nothing out.
static LONG: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_EXACT").is_some());

thread_local! { pub static OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) } }
pub fn on() -> bool { !KINDS.is_empty() && !OFF.get() }

/// The locals that move: each with its value over the dimension, and its two ends.
struct Motion { i: V, top: u32, flip: bool, mv: Vec<(E, A, E, E)>, steps: u32 }
/// A line is given up after this many steps. A proof that shares its parts can be far larger as a tree.
const LONGEST: u32 = 5000;

impl Out {
    /// a with terms for variables, none of a depth below low. No binder in a may catch a variable of the terms. A λ put at a head is contracted.
    pub fn subst(&mut self, a: A, by: &Map<V, A>, low: u32, seen: &mut Map<A, A>) -> A {
        if seen.is_empty() { self.replaced.extend(by.keys()) }
        if a == NONE || self.depth(a) < low || by.is_empty() { return a }
        if let Some(&r) = seen.get(&a) { return r }
        deep();
        macro_rules! go { ($x:expr) => { self.subst($x, by, low, seen) } }
        // A binder of one of the variables hides it.
        let n = self.n(a);
        if let Some(v) = self.parts(n, |_| {}).filter(|v| by.contains_key(v) && !matches!(n, AN::Var(_))) {
            let mut less = by.clone();
            less.remove(&v);
            let inner = |o: &mut Out, b| o.subst(b, &less, low, &mut Map::default());
            let n = match n {
                AN::Lam(v, b) => AN::Lam(v, inner(self, b)),
                AN::Inst(v, b) => AN::Inst(v, inner(self, b)),
                AN::TLam(v, t, b) => AN::TLam(v, go!(t), inner(self, b)),
                AN::Pi(m, v, t, b) => AN::Pi(m, v, go!(t), inner(self, b)),
                AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), inner(self, b)),
                AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), inner(self, b)),
                AN::Coe(v, l) => { let xs = self.lists[l as usize].clone(); let xs = [xs[0], xs[1], inner(self, xs[2]), go!(xs[3])]; AN::Coe(v, self.list(&xs)) }
                _ => unreachable!(),
            };
            let r = self.mk(n);
            seen.insert(a, r);
            return r;
        }
        let n = match n {
            AN::Var(v) => { let r = by.get(&v).copied().unwrap_or(a); seen.insert(a, r); return r }
            AN::App(f, x) => {
                let (g, x) = (go!(f), go!(x));
                if let (AN::Lam(v, b), true) = (self.n(g), g != f) {
                    let d = self.vars[v as usize].depth;
                    let r = self.subst(b, &[(v, x)].into_iter().collect(), d, &mut Map::default());
                    seen.insert(a, r);
                    return r;
                }
                AN::App(g, x)
            }
            AN::Proj(x, l) => { let x = go!(x); let r = self.field(x, l); seen.insert(a, r); return r }
            n => self.map(n, &mut |o, x| o.subst(x, by, low, seen)),
        };
        let r = self.mk(n);
        seen.insert(a, r);
        r
    }
    /// The node with f of its parts.
    pub fn map(&mut self, n: AN, f: &mut dyn FnMut(&mut Out, A) -> A) -> AN {
        macro_rules! go { ($x:expr) => { if $x == NONE { NONE } else { f(self, $x) } } }
        macro_rules! all { ($l:expr) => {{ let xs: Vec<A> = self.lists[$l as usize].clone().into_iter().map(|x| go!(x)).collect(); self.list(&xs) }} }
        match n {
            AN::App(g, x) => AN::App(go!(g), go!(x)),
            AN::Named(g, m, s, x) => AN::Named(go!(g), m, s, go!(x)),
            AN::Lam(v, b) => AN::Lam(v, go!(b)),
            AN::Inst(v, b) => AN::Inst(v, go!(b)),
            AN::TLam(v, t, b) => AN::TLam(v, go!(t), go!(b)),
            AN::Pi(m, v, t, b) => AN::Pi(m, v, go!(t), go!(b)),
            AN::Sigma(v, t, b) => AN::Sigma(v, go!(t), go!(b)),
            AN::Let(v, t, e, b) => AN::Let(v, go!(t), go!(e), go!(b)),
            AN::Ann(t, e) => AN::Ann(go!(t), go!(e)),
            AN::Proj(x, l) => AN::Proj(go!(x), l),
            AN::Record(l, xs) => AN::Record(l, all!(xs)),
            AN::Tuple(xs) => AN::Tuple(all!(xs)),
            AN::Raw(s, xs) => AN::Raw(s, all!(xs)),
            AN::Coe(v, xs) => AN::Coe(v, all!(xs)),
            AN::Unfold(k, x) => AN::Unfold(k, go!(x)),
            AN::Site(k, x) => AN::Site(k, go!(x)),
            AN::Mark(k, x) => AN::Mark(k, go!(x)),
            AN::Elim(x, ms, cs) => AN::Elim(go!(x), all!(ms), all!(cs)),
            AN::Case(c, s, b) => AN::Case(c, s, go!(b)),
            n => n,
        }
    }
}

impl Tr {
    /// In a theorem's proof, antt may find these terms by itself.
    pub fn small(&self, xs: &[A]) -> bool { SHORT > 0 && !self.l.dec.on && self.l.split.whole.is_some() && (xs.is_empty() || !*LONG && xs.iter().all(|&x| self.l.o.tree(x) <= SHORT)) }
    /// λ v. b, η-contracted in a theorem's proof.
    pub fn lam(&mut self, v: V, b: A) -> A {
        let o = &self.l.o;
        if let (AN::App(f, x), true) = (o.n(b), self.small(&[])) {
            if o.n(x) == AN::Var(v) && o.depth(f) < o.vars[v as usize].depth && o.inferable(f) {
                let mut h = f;
                while let AN::App(g, _) | AN::Named(g, ..) = o.n(h) { h = g }
                let short = |g: &str| h == f && matches!(g, "all-at" | "eq-out" | "and-fst" | "and-snd" | "iff-fst" | "iff-snd" | "not-at");
                if !matches!(o.n(h), AN::Global(g, _) if crate::names::is_ctor(o.text(g)) || short(o.text(g))) { return f }
            }
        }
        self.l.o.lam(v, b)
    }
    /// Introductions, against El or their native forms.
    fn intro(&mut self, k: K, xs: &[E], p: E, s: Sh) -> Option<A> {
        if !self.small(&[]) { return None }
        let ys = self.cx.spine(p).1;
        let con = |tr: &mut Tr, name: &str, xs: &[A]| { let (t, r) = (tr.form_ty(s, p), tr.l.o.call(name, "", xs)); tr.l.o.optional(t, r) };
        let (c, known) = (self.cx.head_const(p)?, self.known.clone());
        match (k, self.shape(s)) {
            (K::AndI, Shape::El) if c == known.and && ys.len() == 2 => {
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], ys[0], EL), self.check(xs[3], ys[1], EL)];
                Some(self.base("∧ᵖ_intro", "", &r))
            }
            (K::IffI, Shape::El) if c == known.iff && ys.len() == 2 && self.cheap() => {
                let (u, a, b) = (self.sh(Shape::Pi(Some(EL), EL)), self.cx.mk(Pi(ys[0], ys[1])), self.cx.mk(Pi(ys[1], ys[0])));
                let r = [self.val(ys[0]), self.val(ys[1]), self.check(xs[2], a, u), self.check(xs[3], b, u)];
                Some(self.base("↔ᵖ_intro", "", &r))
            }
            (K::ExI, Shape::Ex(b)) => {
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                if !self.soft(xs[0], ys[0]) || !self.fits_line(b, q) { return None }
                let h = self.check(xs[3], q, b);
                let r = self.l.o.tuple(&[w, h]);
                Some(con(self, "∣◌∣₁", &[r]))
            }
            (K::ExI, Shape::El) if c == known.exists && ys.len() == 2 => {
                if !self.soft(xs[0], ys[0]) { return None }
                let (w, q) = (self.first_arg(xs[2], ys[0]), self.cx.beta(ys[1], &[xs[2]]));
                let (h, l, a, f) = (self.check(xs[3], q, EL), self.alev(ys[0]), self.ty(ys[0]), self.val(p));
                let AN::App(_, f) = self.l.o.n(f) else { return None };
                Some(if self.small(&[a, f]) { con(self, "ex-in-con", &[w, h]) } else { self.l.o.call("∃ᵖ_of", &l, &[a, f, w, h]) })
            }
            (K::Inl | K::Inr, Shape::Or(a, b)) => {
                let h = if k == K::Inl { self.check(xs[2], ys[0], a) } else { self.check(xs[2], ys[1], b) };
                let t = self.form_ty(s, p);
                self.small(&[t]).then(|| con(self, if k == K::Inl { "inl-con" } else { "inr-con" }, &[h]))
            }
            (K::Inl | K::Inr, Shape::El) if c == known.or && ys.len() == 2 => {
                let (h, a, b) = (self.check(xs[2], ys[(k == K::Inr) as usize], EL), self.val(ys[0]), self.val(ys[1]));
                Some(if self.small(&[a, b]) { con(self, if k == K::Inl { "or-l-con" } else { "or-r-con" }, &[h]) } else { self.l.o.call(if k == K::Inl { "∨ᵖ_left" } else { "∨ᵖ_right" }, "", &[a, b, h]) })
            }
            _ => None,
        }
    }
    /// A step between El and a native type, with the codes left to antt (Base.Exact.Short).
    pub fn short(&mut self, name: &str, l: &str, xs: &[A]) -> Option<A> {
        let left = match name { "∀ᵖ_intro" | "∀ᵖ_elim" | "∧ᵖ_intro" | "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_intro" | "↔ᵖ_mp" | "↔ᵖ_mpr" => 2, "¬ᵖ_intro" | "¬ᵖ_elim" => 1, "≡ᵖ_intro" | "∃ᵖ_intro" => 3, "≡ᵖ_elim" | "∨ᵖ_intro" | "∨ᵖ_elim" => 4, _ => return None };
        if !self.small(&xs[..left]) { return None }
        let o = &mut self.l.o;
        let con = |o: &mut Out, code: &str, l: &str, n: usize, name: &str, ys: &[A]| { let (c, r) = (o.call(code, l, &xs[..n]), o.call(name, "", ys)); let t = o.call("El", "", &[c]); o.optional(t, r) };
        let one = l.split(',').next().unwrap();
        Some(match name {
            "∀ᵖ_intro" => con(o, "Allᵖ", l, 2, "all-con", &xs[2..]),
            "≡ᵖ_intro" => con(o, "Eqᵖ", l, 3, "eq-con", &xs[3..]),
            "∧ᵖ_intro" => con(o, "Andᵖ", "", 2, "and-con", &xs[2..]),
            "↔ᵖ_intro" => con(o, "Iffᵖ", "", 2, "iff-con", &xs[2..]),
            "¬ᵖ_intro" => con(o, "Notᵖ", "", 1, "not-con", &xs[1..]),
            "∃ᵖ_intro" if o.inferable(xs[4]) => con(o, "Existsᵖ", one, 2, "ex-con", &[xs[4], xs[3]]),
            "∨ᵖ_intro" if o.inferable(xs[6]) => con(o, "Orᵖ", "", 2, "or-con", &[xs[6], xs[4], xs[5]]),
            "∀ᵖ_elim" if o.inferable(xs[2]) => o.call("all-at", "", &xs[2..]),
            "≡ᵖ_elim" if o.inferable(xs[4]) => o.call("eq-out", "", &[xs[4], xs[1]]),
            "∧ᵖ_left" | "∧ᵖ_right" | "↔ᵖ_mp" | "↔ᵖ_mpr" if o.inferable(xs[2]) => o.call(match name { "∧ᵖ_left" => "and-fst", "∧ᵖ_right" => "and-snd", "↔ᵖ_mp" => "iff-fst", _ => "iff-snd" }, "", &xs[2..]),
            "¬ᵖ_elim" if o.inferable(xs[1]) => o.call("not-at", "", &xs[1..]),
            "∨ᵖ_elim" if o.inferable(xs[6]) => {
                let (t, r) = (o.call("◌∨₁◌", l, &xs[2..4]), o.call("or-out-con", "", &[xs[6], xs[4], xs[5]]));
                o.optional(t, r)
            }
            _ => return None,
        })
    }
    fn kind(&self, e: E) -> Option<(K, Vec<E>, Ls)> {
        let Const(c, ls) = self.cx.n(self.cx.head(e)) else { return None };
        let &(k, n) = KINDS.get(&c)?;
        let xs = self.cx.spine(e).1;
        (xs.len() == n).then_some((k, xs, ls))
    }
    fn equation(&mut self, p: E) -> Option<[E; 3]> {
        let (f, xs) = self.cx.spine(p);
        (matches!(self.cx.n(f), Const(c, _) if c == self.known.eq) && xs.len() == 3).then(|| [xs[0], xs[1], xs[2]])
    }
    fn mk_eq(&mut self, t: E, a: E, b: E) -> E { let l = self.cx.sort_of(t); let f = self.cx.konst(self.known.eq, &[l]); self.cx.apps(f, &[t, a, b]) }
    /// e without the ids around it.
    fn bare(&self, mut e: E) -> E {
        loop {
            match self.kind(e) {
                Some((K::Id, xs, _)) => e = xs[1],
                Some((K::Arg, xs, _)) if self.cheap() && matches!(self.cx.n(xs[4]), Lam(_, b) if self.cx.n(b) == Var(0)) => e = xs[5],
                Some((K::Symm, xs, _)) if self.cheap() => match self.kind(xs[3]) { Some((K::Symm, ys, _)) => e = ys[3], Some((K::Refl | K::Rfl, ..)) => e = xs[3], _ => return e },
                _ => return e,
            }
        }
    }
    /// Are all leaves of the tree e reversed?
    fn reversed(&self, e: E, seen: &mut Set<E>) -> bool {
        let e = self.bare(e);
        if !seen.insert(e) { return true }
        match self.kind(e) {
            Some((K::Arg, xs, _)) => self.reversed(xs[5], seen),
            Some((K::Fun, xs, _)) => self.reversed(xs[4], seen),
            Some((K::Congr, xs, _)) => self.reversed(xs[6], seen) && self.reversed(xs[7], seen),
            Some((K::Imp, xs, _)) => self.reversed(xs[4], seen) && self.reversed(xs[5], seen),
            Some((K::ImpL | K::ImpR, xs, _)) => self.reversed(xs[3], seen),
            Some((K::Refl | K::Rfl | K::Symm, ..)) => true,
            _ => false,
        }
    }
    fn new_motion(&mut self, es: &[E], flip: bool) -> Motion {
        let top = self.cx.above(es);
        let i = match self.l.dims.get(&top) { Some(&i) => i, None => {
            let i = self.l.o.new_var("i", top * 2);
            self.l.o.vars[i as usize].ty = self.l.o.global("𝕀", "");
            self.l.dims.insert(top, i);
            i
        } };
        Motion { i, top, flip, mv: vec![], steps: 0 }
    }
    fn mover(&mut self, mo: &mut Motion, t: E, value: A, from: E, to: E) -> E {
        mo.top = (mo.top + 1).max(self.l.o.depth(value) / 2 + 1).max(self.cx.above(&[t, from, to]));
        let tag = self.first_tag(t);
        let x = self.cx.local(mo.top, t, tag);
        mo.mv.push((x, value, from, to));
        x
    }
    fn line_end(&mut self, mv: &[(E, A, E, E)], e: E, to: bool) -> E {
        let (xs, ys): (Vec<E>, Vec<E>) = mv.iter().map(|m| (m.0, if to { m.3 } else { m.2 })).unzip();
        let r = self.cx.subst(e, &xs, &ys);
        self.cx.head_beta(r)
    }
    fn settle(&mut self, mv: &[(E, A, E, E)], a: A) -> A {
        let Some(first) = mv.first() else { return a };
        let by: Map<V, A> = mv.iter().map(|m| (self.v(m.0, false), m.1)).collect();
        self.l.o.subst(a, &by, self.cx.level(first.0) * 2, &mut Map::default())
    }
    /// The term that goes from a to b in t as e says, over the moving locals.
    fn along_line(&mut self, mo: &mut Motion, e: E, t: E, a: E, b: E) -> Option<E> {
        deep();
        mo.steps += 1;
        if mo.steps > LONGEST { return None }
        let e = self.bare(e);
        let sort = |tr: &mut Tr, p: E| tr.cx.infer(p);
        match self.kind(e) {
            Some((K::Arg, xs, _)) => { let x = self.along_line(mo, xs[5], xs[0], xs[2], xs[3])?; return Some(self.cx.beta(xs[4], &[x])) }
            Some((K::Fun, xs, _)) => { let u = self.cx.infer(xs[2]); let f = self.along_line(mo, xs[4], u, xs[2], xs[3])?; return Some(self.cx.beta(f, &[xs[5]])) }
            Some((K::Congr, xs, _)) => {
                let u = self.cx.mk(Pi(xs[0], xs[1]));
                let (f, x) = (self.along_line(mo, xs[6], u, xs[2], xs[3])?, self.along_line(mo, xs[7], xs[0], xs[4], xs[5])?);
                return Some(self.cx.beta(f, &[x]));
            }
            Some((K::Refl | K::Rfl, xs, _)) => return Some(xs[1]),
            Some((K::Imp, xs, _)) => {
                let (u, v) = (sort(self, xs[0]), sort(self, xs[2]));
                let (p, q) = (self.along_line(mo, xs[4], u, xs[0], xs[1])?, self.along_line(mo, xs[5], v, xs[2], xs[3])?);
                return Some(self.cx.mk(Pi(p, q)));
            }
            Some((K::ImpL, xs, _)) => { let u = sort(self, xs[0]); let p = self.along_line(mo, xs[3], u, xs[0], xs[1])?; return Some(self.cx.mk(Pi(p, xs[2]))) }
            Some((K::ImpR, xs, _)) => { let u = sort(self, xs[1]); let q = self.along_line(mo, xs[3], u, xs[1], xs[2])?; return Some(self.cx.mk(Pi(xs[0], q))) }
            Some((k @ (K::Forall | K::Funext), xs, _)) if !mo.flip && !self.cx.is_prop(t) => {
                let n = xs.len();
                if let Lam(d, h) = self.cx.n(xs[n - 1]) {
                    if !self.soft(d, xs[0]) { return None }
                    let tag = self.first_tag(d);
                    // above all that the line may give it as an argument
                    let floor = self.cx.local(mo.top, d, tag);
                    let y = self.fresh(xs[n - 1], d, tag, &[&xs[..], &[floor]].concat());
                    let (h, f, g) = (self.cx.inst(h, &[y]), self.cx.beta(xs[n - 3], &[y]), self.cx.beta(xs[n - 2], &[y]));
                    let u = if k == K::Funext { self.cx.beta(xs[1], &[y]) } else { sort(self, f) };
                    let mark = mo.mv.len();
                    mo.top = mo.top.max(self.cx.level(y));
                    let body = self.along_line(mo, h, u, f, g)?;
                    let mv = mo.mv.split_off(mark);
                    let r = self.first_arg(body, u);
                    let r = self.settle(&mv, r);
                    let (v, from, to) = (self.v(y, false), self.line_end(&mv, body, false), self.line_end(&mv, body, true));
                    let (r, fam) = (self.l.o.lam(v, r), self.cx.bind(Pi, &[y], u));
                    let [from, to] = [from, to].map(|x| { let l = self.cx.bind(Lam, &[y], x); let Lam(d, b) = self.cx.n(l) else { unreachable!() }; self.cx.remk(xs[n - 1], Lam(d, b)) });
                    let x = self.mover(mo, fam, r, from, to);
                    if k == K::Funext { return Some(x) }
                    let z = self.cx.mk(Var(0));
                    let z = self.cx.app(x, z);
                    return Some(self.cx.remk(xs[n - 1], Pi(d, z)));
                }
            }
            _ => {}
        }
        if !mo.flip && self.cheap() {
            let (mark, top) = (mo.mv.len(), mo.top);
            if let Some(r) = self.tried(|tr| tr.along_congr(mo, e)) { return Some(r) }
            mo.mv.truncate(mark);
            mo.top = top;
        }
        let (e, a, b) = match self.kind(e) { Some((K::Symm, xs, _)) if mo.flip => (xs[3], b, a), _ => (e, a, b) };
        let path = self.sh(Shape::Path);
        let (h, s, p) = self.infer(e);
        let (h, a, b) = match self.equation(p) {
            Some([u, c, d]) if s == path && self.soft(u, t) => (h, c, d),
            _ => { let q = self.mk_eq(t, a, b); (self.coerce(h, s, p, path, q), a, b) }
        };
        let h = if self.l.o.inferable(h) { h } else { let q = self.mk_eq(t, a, b); let u = self.form_ty(path, q); self.l.o.mk(AN::Ann(u, h)) };
        let i = self.l.o.var(mo.i);
        let h = self.l.o.app(h, i);
        Some(if mo.flip { self.mover(mo, t, h, b, a) } else { self.mover(mo, t, h, a, b) })
    }
    /// The pairs of parameters, if c is a theorem with congr in its name that says L = R, where R is L with other parameters for some of its own.
    fn congruence(&mut self, c: Name, ls: Ls) -> Option<std::rc::Rc<Congr>> {
        if let Some(r) = self.congrs.get(&c) { return r.clone() }
        let r = (|| {
            if !matches!(decl(c).kind, Kind::Thm(_)) || !show(c).contains("congr") || KINDS.contains_key(&c) { return None }
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.cx.open_pis(t, 1, usize::MAX);
            let [t, l, r] = self.equation(r)?;
            let (mut todo, mut pairs, mut own) = (vec![(l, r)], vec![], Set::default());
            while let Some((a, b)) = todo.pop() {
                match (self.cx.n(a), self.cx.n(b)) {
                    (Local(..), Local(..)) => { own.insert(a); if a != b && !pairs.contains(&(a, b)) { pairs.push((a, b)) } }
                    (App(f, x), App(g, y)) | (Lam(f, x), Lam(g, y)) | (Pi(f, x), Pi(g, y)) => todo.extend([(f, g), (x, y)]),
                    (Proj(_, _, x), Proj(_, _, y)) => todo.push((x, y)),
                    _ => if a != b { return None },
