// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a path where Lean finds two terms equal by a hard step, one that antt doesn't take (kernel.rs), and casts the proof along it.
//! The comparison is replayed: soft steps are left to antt, a hard step is a lemma of the base, and a congruence is a line λ i. t,
//! in which some locals of t move along paths. Only proofs are cast so. Data that need a cast get Lean's own, by `repair`, before they are translated.
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::{Sh, Shape, EL};
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// Evidence that the translations of two terms are equal: antt converts them, or there is a path in their common type,
/// or a path between the pairs of type and term (H in Base.Paths).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ev { Refl, Path(A), Het(A) }
#[derive(Default)]
pub struct Memo { eq: Map<(E, E), (Ev, T)>, whnf: Map<E, (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32 }
/// The local x goes from one term to another. Its value is `path` at the line's variable.
struct Move { x: E, from: E, to: E, path: A }
/// The locals that move have levels above base.
struct Motion { base: u32, mv: Vec<Move> }
/// Where an argument goes: it stays as far as its type allows, or it goes to a term that Lean finds equal, or to a term by the given evidence.
#[derive(Clone, Copy)]
enum To { Follow, At(E), By(E, Ev) }
/// antt would take too long to count down from a larger numeral.
const WIDE: f64 = 20_000.0;

/// term is a proof of `from`, which Lean finds equal to `to` with the hard trace t. Gives a proof of `to`, and fails for data.
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
    if !proof {
        let n = tr.cx.needs(t);
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
    }
    let ev = tr.eq(from, to);
    tr.carry(term, from, to, ev)
}
/// As cast, where `from` and `to` are equal by soft steps but have large numerals in them. None if no cast is needed.
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
    if !tr.wide(from) && !tr.wide(to) { return None }
    if tr.respelled(from, to, &mut Set::default()) { return None }
    let ev = tr.at_variables(from, to);
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
}
/// A proof of the equation p in the shape s, if its sides are equal by a hard step.
pub fn refl(tr: &mut Tr, p: E, s: Sh) -> Option<A> {
    let (f, xs) = tr.cx.spine(p);
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    let m = tr.cx.mark();
    let yes = tr.cx.defeq(xs[1], xs[2]);
    let t = tr.cx.take(m);
    if !yes || !tr.cx.is_hard(t) { return None }
    let ev = tr.eq(xs[1], xs[2]);
    tr.has_type(xs[1], xs[0]);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(Shape::Path));
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
}
/// term, a proof of t, as a proof of the weak head normal form of t. It fails for data.
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
    if !proof { fail!("hard-data", "the normal form of {}", tr.cx.show(t, 3)) }
    let (w, ev) = tr.whnf_ev(t);
    (tr.carry(term, t, w, ev), w)
}

impl Tr {
    /// Tr::check, and again on the repaired term if data met a hard step.
    pub fn check_repaired(&mut self, e: E, p: E, s: Sh) -> A {
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        match attempt(|| self.check(e, p, s)) {
            Ok(a) => a,
            Err(f) if f.kind == "hard-data" => {
                self.cx.drop_to(m);
                if self.l.aux.len() > aux { self.l.forget_proofs() }
                self.l.aux.truncate(aux);
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                let e = self.cx.repair(e, None);
                self.check(e, p, s)
            }
            Err(f) => std::panic::resume_unwind(Box::new(f)),
        }
    }
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
        if ev == Ev::Refl { return term }
        let p = self.as_path(ev, from, to);
        let (a, b) = (self.val(from), self.val(to));
        self.l.o.call("El-cast", "", &[a, b, p, term])
    }
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    /// Asks what Lean does, hard steps included, and drops the trace.
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.quiet(|c| c.in_mode(0, f)) }
    fn must_soft(&mut self, a: E, b: E) { if !self.soft(a, b) { fail!("paths", "not equal by soft steps: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    /// Adds to the trace what antt needs to see that a has the type t.
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must_soft(u, t) }
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }

    fn deeper(&mut self, t: E, s: E) {
        self.cx.tick();
        self.l.paths.depth += 1;
        if self.l.paths.depth > 5000 { fail!("paths", "nested too deeply: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
    }

    /// The level of e's type, that type as a value, and e.
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.l.o.path(&l, u, a, b) }
    fn as_path(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Path(p) => p,
            Ev::Refl => {
                let t = self.cx.infer(a);
                let (l, u, x) = (self.alev(t), self.ty(t), self.val(a));
                let f = self.l.o.global("Eq-refl", &l);
                let f = self.l.o.named(f, Mode::Implicit, "α", u);
                self.l.o.app(f, x)
            }
            Ev::Het(h) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
        }
    }
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Het(h) => h,
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            Ev::Path(p) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
        }
    }
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Het(h) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
        }
    }
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
        match (p, q) {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Ev::Path(p), Ev::Path(q)) => {
                let t = self.cx.infer(a);
                let (l, u, x, y, z) = (self.alev(t), self.ty(t), self.val(a), self.val(b), self.val(c));
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
            }
            _ => {
                let (p, q) = (self.as_het(p, a, b), self.as_het(q, b, c));
                let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c));
                Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q]))
            }
        }
    }

    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    /// e at the start or the end of the motion.
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
        if self.cx.level(e) <= mo.base { return e }
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        self.cx.subst(e, &xs, &ys)
    }
    /// λ i. body, with lets for the moving locals in es.
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        let i = match self.l.paths.dims.get(&mo.base) { Some(&i) => i, None => {
            let i = self.l.o.new_var("i", mo.base * 2);
            self.l.paths.dims.insert(mo.base, i);
            i
        } };
        let (iv, mut r) = (self.l.o.var(i), body);
        for m in mo.mv.iter().rev() {
            if !seen.contains(&m.x) { continue }
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            r = self.l.o.mk(AN::Let(v, t, x, r));
        }
        self.l.o.lam(i, r)
    }
    /// The two ends of e and its line, where e's type t doesn't move.
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        self.has_type(a, t); self.has_type(b, t);
        let (u, l) = (self.path_ty(t, a, b), self.dim_line(mo, &[e], v));
        (a, b, self.l.o.mk(AN::Ann(u, l)))
    }
    /// The two ends of e, and why they are equal.
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        let t = self.cx.infer(e);
        let t0 = self.end(mo, t, false);
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        self.has_type(a, t0); self.has_type(b, t1);
        let (l, u, x) = self.point(e);
        let xs = [self.val(t0), self.val(a), self.val(t1), self.val(b)];
        let (h, body) = (self.l.o.call("H", &l, &xs), self.l.o.tuple(&[u, x]));
        let r = self.dim_line(mo, &[e, t], body);
        (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))))
    }
    /// A local of the type d that goes from a to b, or a itself if nothing moves.
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
        let still = self.cx.level(d) <= mo.base;
        if still && ev == Ev::Refl { return a }
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let (d0, d1, l) = self.plain_line(mo, d, s);
            self.has_type(a, d0); self.has_type(b, d1);
            let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, self.as_het(ev, a, b)];
            let lev = self.alev(d0);
            self.l.o.call("H-over", &lev, &xs)
        };
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, DATA);
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    fn moving_proof(&mut self, mo: &mut Motion, d: E, a: E, b: E) -> E {
        if self.cx.level(d) <= mo.base { return a }
        let z = self.cx.lzero();
        let s = self.cx.mk(Sort(z));
        let (d0, d1, l) = self.plain_line(mo, d, s);
        let xs = [self.val(d0), self.val(d1), l, self.check(a, d0, EL)];
        let path = self.l.o.call("El-over", "", &xs);
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    /// A Π-type over moving locals that goes from p to q.
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "not function types: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
        let (u, ev) = (self.cx.sort_of(a), self.eq(a, a2));
        let su = self.cx.mk(Sort(u));
        let x = self.moving(mo, su, a, a2, ev);
        if self.cx.loose(b) == 0 && self.cx.loose(b2) == 0 {
            let (v, ev) = (self.cx.sort_of(b), self.eq(b, b2));
            let sv = self.cx.mk(Sort(v));
            let y = self.moving(mo, sv, b, b2, ev);
            return self.cx.remk(p, Pi(x, y));
        }
        let (f, g) = (self.cx.remk(p, Lam(a, b)), self.cx.remk(q, Lam(a2, b2)));
        let y = self.cx.local(mo.base, a, 0);
        let by = self.cx.inst(b, &[y]);
        let v = self.cx.sort_of(by);
        let sv = self.cx.mk(Sort(v));
        let (d, ev) = (self.cx.mk(Pi(x, sv)), self.eq(f, g));
        let y = self.moving(mo, d, f, g, ev);
        if y == f { return p }
        let v0 = self.cx.mk(Var(0));
        let r = self.cx.app(y, v0);
        self.cx.remk(p, Pi(x, r))
    }
    /// A function that goes from f to g, and its type as a Π.
    fn moving_fun(&mut self, mo: &mut Motion, f: E, g: E, ev: Ev) -> (E, E) {
        let p = self.type_whnf(f);
        let d = if let Ev::Het(_) = ev { let q = self.type_whnf(g); self.moving_pi(mo, p, q) } else { p };
        (self.moving(mo, d, f, g, ev), d)
    }
    /// f, a term over moving locals, at arguments that go from xs to ys.
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
        let mut t = self.cx.infer(f);
        for (&a, &y) in xs.iter().zip(ys) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !matches!(self.cx.n(t), Pi(..)) {
                let (g, h, ev) = self.finish(mo, f);
                mo.mv.clear();
                (f, t) = self.moving_fun(mo, g, h, ev);
            }
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "not a function type: {}", self.cx.show(t, 4)) };
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
                let (y, ev) = match y {
                    To::By(y, ev) => (y, ev),
                    To::At(y) => (y, self.eq(a, y)),
                    To::Follow => {
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        if self.cx.level(d) <= mo.base || self.soft(u, d1) { (a, Ev::Refl) } else {
                            let y = self.cx.lean_cast(a, d1);
                            let ev = self.k_het(y);
                            (y, self.sym(ev, y, a))
                        }
                    }
                };
                self.moving(mo, d, a, y, ev)
            };
            f = self.cx.app(f, z);
            t = self.cx.inst(b, &[z]);
        }
        f
    }
    /// Where f xs goes and why, if f goes to g by ev and xs go to ys.
    fn along(&mut self, f: E, g: E, ev: Ev, xs: &[E], ys: &[To]) -> (E, Ev) {
        if xs.is_empty() { return (g, ev) }
        let mut all = vec![f, g];
        all.extend(xs);
        all.extend(ys.iter().filter_map(|y| match *y { To::Follow => None, To::At(y) | To::By(y, _) => Some(y) }));
        let mut mo = self.motion(&all);
        let h = if ev == Ev::Refl { g } else { self.moving_fun(&mut mo, f, g, ev).0 };
        let e = self.moving_args(&mut mo, h, xs, ys);
        let (a, b, ev) = self.finish(&mo, e);
        let from = self.cx.apps(f, xs);
        self.one_type(a, from);
        (b, ev)
    }
    fn follow(&mut self, f: E, g: E, ev: Ev, xs: &[E]) -> (E, Ev) { self.along(f, g, ev, xs, &vec![To::Follow; xs.len()]) }
    fn congr(&mut self, t: E, s: E) -> Ev {
        let ((f, xs), (g, ys)) = (self.cx.spine(t), self.cx.spine(s));
        let ev = match (self.cx.n(f), self.cx.n(g)) { (Const(c, _), Const(d, _)) if c == d => Ev::Refl, _ => self.eq(f, g) };
        let ys: Vec<To> = ys.iter().map(|&y| To::At(y)).collect();
        let (b, ev) = self.along(f, g, ev, &xs, &ys);
        self.one_type(b, s);
        ev
    }
    fn proj_line(&mut self, s: Name, i: u32, x: E, y: E, ev: Ev) -> (E, Ev) {
        if ev == Ev::Refl { return (self.cx.mk(Proj(s, i, y)), ev) }
        let mut mo = self.motion(&[x, y]);
        let mut d = self.type_whnf(x);
        if let Ev::Het(_) = ev {
            let u = self.type_whnf(y);
            let ((f, ps), (_, qs)) = (self.cx.spine(d), self.cx.spine(u));
            let qs: Vec<To> = qs.iter().map(|&y| To::At(y)).collect();
            d = self.moving_args(&mut mo, f, &ps, &qs);
        }
        let z = self.moving(&mut mo, d, x, y, ev);
        let e = self.cx.mk(Proj(s, i, z));
        let (_, b, ev) = self.finish(&mo, e);
        (b, ev)
    }
    fn lam_congr(&mut self, t: E, s: E) -> Ev {
        let (Lam(a, b), Lam(a2, b2)) = (self.cx.n(t), self.cx.n(s)) else { unreachable!() };
        let tag = self.first_tag(a);
        let x = self.fresh(t, a, tag, &[t, s]);
        let bx = self.cx.inst(b, &[x]);
        let (tb, v) = (self.cx.infer(bx), self.v(x, false));
        let ev = self.eq(a, a2);
        if ev != Ev::Refl {
            let (p, y) = (self.as_path(ev, a, a2), self.fresh(s, a2, tag, &[t, s]));
            let (fam, f, lb) = (self.val(tb), self.val(t), self.alev(tb));
            let fam = self.l.o.lam(v, fam);
            let (va, va2) = (self.val(a), self.val(a2));
            let (back, h) = if tag != DATA { (y, self.l.o.call("H-back⁰", &lb, &[va, va2, p, fam, f])) } else {
                let back = self.cx.lean_cast(y, a);
                let ev = self.k_het(back);
                let (k, vb, w) = (self.as_het(ev, back, y), self.val(back), self.v(y, false));
                let (k, vb, l) = (self.l.o.lam(w, k), self.l.o.lam(w, vb), format!("{}, {lb}", self.alev(a)));
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
            };
            let u = self.cx.inst(b, &[back]);
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            self.must_soft(tu, tw);
            let u = self.cx.bind(Lam, &[y], u);
            let r = self.lam_congr(u, s);
            return self.trans(t, Ev::Het(h), u, r, s);
        }
        let cx = self.cx.inst(b2, &[x]);
        let ev = self.eq(bx, cx);
        let l = format!("{}, {}", self.alev(a), self.alev(tb));
        let (f, g) = (self.val(t), self.val(s));
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) => {
                let (ta, fam) = (self.ty(a), self.ty(tb));
                let (fam, p) = (self.l.o.lam(v, fam), self.l.o.lam(v, p));
                Ev::Path(self.l.o.call("P-funext", &l, &[ta, fam, f, g, p]))
            }
            Ev::Het(h) => {
                let tc = self.cx.infer(cx);
                let va = if tag == DATA { self.val(a) } else { let p = self.val(a); self.l.o.call("El-U", "", &[p]) };
                let (fb, fc) = (self.val(tb), self.val(tc));
                let (fb, fc, h) = (self.l.o.lam(v, fb), self.l.o.lam(v, fc), self.l.o.lam(v, h));
                Ev::Het(self.l.o.call("H-funext", &l, &[va, fb, fc, f, g, h]))
            }
        }
    }

    /// The levels and the arguments of the translation of e, a use of a constant of the base.
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
        let (mut a, mut r) = (self.val(e), vec![]);
        loop {
            match self.l.o.n(a) {
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                _ => fail!("paths", "the translation isn't an application of a constant: {}", self.cx.show(e, 2)),
            }
        }
    }
    /// The base's lemma for a hard step of the constant f, by its part in NAMES.tsv.
    fn lemma(&mut self, f: E, part: &str) -> String {
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let u = self.use_sig(c, ls).0;
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "the base has no {part} lemma for {}", show(c)) }
    }
    /// r is Eq.rec α a motive m b t. Gives why it is equal to m.
    fn k_het(&mut self, r: E) -> Ev {
        let xs = self.cx.spine(r).1;
        let (l, a) = self.text_args(r);
        let m = self.val(xs[2]);
        let t = self.cx.infer(xs[3]);
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let u = self.cx.ls(ls)[1];
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        self.must_soft(t, want);
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
    }
    /// Lean's rule K: Eq.rec or HEq.rec on any proof of a = a gives its minor premise.
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let lemma = self.lemma(f, "K");
        let plain = |tr: &mut Tr, r: E| {
            let (l, mut a) = tr.text_args(r);
            // The lemma doesn't take the indices: b for Eq.rec, and β, its code (if α has one) and b for HEq.rec.
            let t = a.pop().unwrap();
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            a.push(t);
            tr.one_type(r, m);
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
        };
        let mark = self.cx.mark();
        let ev = if (0..rec.indices).all(|i| self.soft(xs[first + i], goal[i])) { plain(self, r) } else {
            self.cx.drop_to(mark);
            if !rest.is_empty() { let t = self.type_whnf(m); if !matches!(self.cx.n(t), Pi(..)) { self.cx.drop_to(mark); return None } }
            if rec.indices == 1 { self.k_het(r) } else {
                let mut ys = vec![To::Follow; mi + 1];
                for i in 0..rec.indices { ys[first + i] = To::At(goal[i]) }
                let (r2, ev) = self.along(f, f, Ev::Refl, &xs[..=mi], &ys);
                let k = plain(self, r2);
                self.trans(r, ev, r2, k, m)
            }
        };
        Some(self.follow(r, m, ev, rest))
    }
    /// Acc.rec unfolds once on any proof.
    fn acc_step(&mut self, f: E, c: Name, rec: &Rec, xs: &[E]) -> (E, Ev) {
        let lemma = self.lemma(f, "iota");
        let Const(_, ls) = self.cx.n(f) else { unreachable!() };
        let ls = self.cx.ls(ls);
        let (r, a, t) = (self.cx.apps(f, &xs[..6]), xs[4], xs[5]);
        let (intro, fs) = (self.cx.konst(rec.rules[0].ctor, &ls[1..]), self.cx.spine(t).1);
        let g = self.cx.apps(intro, &[xs[0], xs[1], a]);
        let g = self.cx.infer(g);
        let Pi(p, _) = self.cx.n(g) else { unreachable!() };
        let h = if self.cx.head(t) == intro { fs[3] } else {
            let (ys, _) = self.cx.open_pis(p, self.cx.above(xs), 2);
            let h = self.cx.call("Acc.inv", &ls[1..], &[xs[0], xs[1], a, ys[0], t, ys[1]]);
            self.cx.bind(Lam, &ys, h)
        };
        let rhs = self.cx.import(rec.rules[0].rhs, &decl(c).levels, &ls);
        let u = self.cx.beta(rhs, &[xs[0], xs[1], xs[2], xs[3], a, h]);
        let (l, mut v) = self.text_args(r);
        let h = self.check(h, p, EL);
        v.insert(5, h);
        self.one_type(r, u);
        let ev = Ev::Path(self.l.o.call(&lemma, &l, &v));
        self.follow(r, u, ev, &xs[6..])
    }
    /// The major premise xs[mi] of f xs goes to its normal form.
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
        let (w, ev) = self.whnf_ev(xs[mi]);
        if ev == Ev::Refl { return None }
        let mut ys = vec![To::Follow; xs.len()];
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        if !self.soft(t, u) {
            let u = self.softly(|c| c.whnf(u));
            let ps = self.cx.spine(u).1;
            if ps.len() != params + indices { fail!("paths", "the type of a major premise has other arguments than expected: {}", self.cx.show(u, 3)) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
        }
        ys[mi] = To::By(w, ev);
        Some(self.along(f, f, Ev::Refl, xs, &ys))
    }
    /// Reduces the projection or recursor at the head of e, if Lean can.
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
        let (h, xs) = self.cx.spine(e);
        match self.cx.n(h) {
            Proj(s, i, x) => {
                self.oracle(|c| c.reduce_proj(i, x, cheap))?;
                let (mut w, mut ev) = self.whnf_ev(x);
                if let Str(k) = self.cx.n(w) {
                    let u = self.cx.str_ctor(k);
                    let (w2, ev2) = self.whnf_ev(u);
                    ev = self.trans(x, ev, u, ev2, w2);
                    w = w2
                }
                self.cx.field_of(w, i)?;
                let (p, ev) = self.proj_line(s, i, x, w, ev);
                Some(self.follow(h, p, ev, &xs))
            }
            Const(c, _) => {
                let k = ci(c);
                if !matches!(k.kind, CK::Rec | CK::Quot) { return None }
                self.oracle(|cx| cx.reduce_rec(e, c))?;
                if k.kind == CK::Quot { return self.major_step(h, &xs, k.n as usize, 2, 0) }
                let Kind::Rec(rec) = &decl(c).kind else { unreachable!() };
