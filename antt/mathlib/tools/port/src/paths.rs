// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts along the steps that antt does not take by itself. A conversion of Lean's is replayed: what is soft is left to antt, a hard step
//! is a lemma of base, and a congruence is a line, the term over locals that move. All terms here are typed by soft steps, but for proofs.
use crate::base;
use crate::env::*;
use crate::fail;
use crate::kernel::*;
use crate::out::*;
use crate::sig::EL;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;

/// Why val t and val s are equal: by conversion, by a path in their type, by a path between the points (type, term).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ev { Refl, Path(A), Het(A) }
#[derive(Default)]
pub struct Memo { opens: Option<bool>, eq: Map<(E, E), (Ev, T)>, whnf: Map<(E, bool), (E, Ev, T)>, dims: Map<u32, V>, untwin: Map<E, E>, wide: Map<E, bool>, depth: u32,
    /// The paths that are laws at their arguments.
    laws: Set<A>,
    /// In a theorem's body.
    pub theorem: bool, /** the walk may open boxed types */ full: bool, opened: u32 }
impl Memo {
    pub fn forget(&mut self) { *self = Memo { theorem: self.theorem, ..Memo::default() } }
    pub fn retain(&mut self, keep: impl Fn(A) -> bool) {
        let ev = |e: &Ev| match *e { Ev::Refl => true, Ev::Path(a) | Ev::Het(a) => keep(a) };
        self.eq.retain(|_, x| ev(&x.0)); self.whnf.retain(|_, x| ev(&x.1));
    }
}
/// The local x goes from one term to another; path at a dimension is its value.
struct Move { x: E, from: E, to: E, path: A }
/// The locals that move have levels above base.
struct Motion { base: u32, mv: Vec<Move> }
/// Where an argument goes.
#[derive(Clone, Copy)]
enum To { Follow, At(E), By(E, Ev) }

/// term has the type 'from' (El of it, for a proof), and Lean finds from and to equal with the hard trace t.
pub fn cast(tr: &mut Tr, term: A, from: E, to: E, proof: bool, t: T) -> A {
    if !proof {
        if let Some(t) = tr.cx.bearable(t) { tr.cx.push(t); return term }
        let n = tr.cx.needs(t);
        fail!("hard-data", "{:?}: {} ≟ {}", n.hard, tr.cx.show(from, 3), tr.cx.show(to, 3))
    }
    if let Some(r) = tr.heq_move(term, from, to) { return r }
    let m = tr.cx.mark();
    let ev = tr.watched(from, to, |tr| tr.eq(from, to));
    let t = tr.cx.take(m);
    if ev == Ev::Refl { return tr.opened(term, t).unwrap_or_else(|| { tr.cx.push(t); term }) }
    let Some(k) = tr.local(t) else { tr.cx.push(t); return tr.closing(m, |tr| tr.carry(term, from, to, ev)) };
    let p = tr.as_path(ev, from, to);
    let p = tr.unfold_in(k, p);
    tr.carry(term, from, to, Ev::Path(p))
}
/// A proof of 'from', which is 'to' by soft steps over large numerals.
pub fn over_numerals(tr: &mut Tr, term: A, from: E, to: E) -> Option<A> {
    let ev = tr.at_variables(from, to);
    (ev != Ev::Refl).then(|| tr.carry(term, from, to, ev))
}
/// An equation that holds by rfl through a hard step: the path between its sides.
pub fn refl(tr: &mut Tr, p: E, s: crate::sig::Sh) -> Option<A> {
    let (f, xs) = tr.cx.spine(p);
    if tr.cx.head_const(f) != Some(tr.known.eq) || xs.len() != 3 || xs[1] == xs[2] || tr.cx.is_prop(xs[0]) { return None }
    let m = tr.cx.mark();
    let yes = tr.cx.defeq(xs[1], xs[2]);
    let t = tr.cx.take(m);
    if !yes || !tr.cx.is_hard(t) { return None }
    let ev = tr.watched(xs[1], xs[2], |tr| tr.eq(xs[1], xs[2]));
    tr.has_type(xs[1], xs[0]);
    let (h, path) = (tr.as_path(ev, xs[1], xs[2]), tr.sh(crate::sig::Shape::Path));
    let h = tr.closing(m, |tr| tr.by_laws(h, xs[1], xs[2]).unwrap_or(h));
    Some(if s == EL { tr.to_el(h, path, p) } else { h })
}
/// The proof term of t, as a proof of the weak head normal form of t.
pub fn cast_whnf(tr: &mut Tr, term: A, t: E, proof: bool) -> (A, E) {
    if !proof { fail!("hard-data", "whnf {}", tr.cx.show(t, 3)) }
    let (mut w, mut ev) = tr.watched(t, t, |tr| tr.whnf_ev(t));
    if boxes() && !matches!(tr.cx.n(w), Pi(..)) && !tr.cx.head_const(w).is_some_and(|c| ci(c).kind == CK::Ind) {
        let was = std::mem::replace(&mut tr.l.paths.full, true);
        (w, ev) = tr.whnf_ev(t);
        tr.l.paths.full = was;
    }
    (tr.carry(term, t, w, ev), w)
}

impl Tr {
    /// In a readable proof, where t has the type of morphisms, which stops the look-up of codes: the shut types, heads and casts of t,
    /// as the index of an Unfold. The rest is pushed. After a dozen such steps the names go on the line.
    fn local(&mut self, t: T) -> Option<u32> {
        if t == 0 || !self.l.dec.on || !self.l.dec.rw.local || !self.l.paths.theorem || self.l.paths.opened >= 12 || self.open.is_none() { return None }
        let here = |c: Name| sealed(c) && (env().heads.contains(&c) || env().casts.contains(&c) || env().former(decl(c).ty) == Some(true));
        let (mine, rest): (Vec<E>, Vec<E>) = self.cx.needs(t).unfold.into_iter().partition(|&e| here(self.cx.head_const(e).unwrap()));
        if !mine.iter().any(|&e| { let c = self.cx.head_const(e).unwrap(); show(c).starts_with("Quiver.Hom") || self.l.dec.wide && shut_type(c) }) { return None }
        let [mine, rest] = [mine, rest].map(|v| v.into_iter().fold(0, |r, e| { let k = self.cx.unfold_trace(e); self.cx.union(r, k) }));
        let items = self.items_of(mine);
        let mut names = crate::pretty::short_line(&self.line(&items));
        names.retain(|n| crate::dec::has_slot(n));
        if names.is_empty() { return None }
        self.cx.push(rest);
        self.l.paths.opened += 1;
        let all = &mut self.l.split.unfolds;
        Some(all.iter().position(|u| *u == names).unwrap_or_else(|| { all.push(names); all.len() - 1 }) as u32)
    }
    /// The proof h, for a place whose type is its own by the soft trace t.
    pub fn opened(&mut self, h: A, t: T) -> Option<A> {
        let k = self.local(t)?;
        Some(self.unfold_in(k, h))
    }
    fn unfold_in(&mut self, k: u32, h: A) -> A {
        let mut xs: Vec<A> = self.l.split.unfolds[k as usize].clone().iter().map(|n| self.l.o.global(n, "")).collect();
        let text = format!("cunfold {} in $:", vec!["$g"; xs.len()].join(" "));
        xs.push(h);
        self.l.o.raw(&text, &xs)
    }
    /// What a checked proof still needs of these for its own data and lines.
    pub fn opened_whole(&mut self, a: A, t: T) -> (A, T) {
        let m = self.cx.mark();
        match self.local(t) { Some(k) => (self.unfold_in(k, a), self.cx.take(m)), None => (a, t) }
    }
    /// check, and where data meet a hard step, check of the repaired term.
    pub fn check_repaired(&mut self, e: E, p: E, s: crate::sig::Sh) -> A {
        let (m, aux) = (self.cx.mark(), self.l.aux.len());
        self.l.paths.theorem = true;
        match attempt(|| self.check(e, p, s)) {
            Ok(a) => a,
            Err(f) if f.kind == "hard-data" => {
                self.cx.drop_to(m);
                self.l.give_up(aux);
                (self.l.in_proof, self.l.paths.depth, self.cx.k.mode) = (true, 0, 0);
                let e = self.cx.repair(e, None);
                self.check(e, p, s)
            }
            Err(f) => std::panic::resume_unwind(Box::new(f)),
        }
    }
    fn watched<R>(&mut self, a: E, b: E, f: impl FnOnce(&mut Tr) -> R) -> R {
        static LOG: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| logs("paths"));
        if !*LOG { return f(self) }
        let (name, t0, s0, n0) = (crate::level::show_item(self.l.item), std::time::Instant::now(), self.cx.k.steps, self.l.o.nodes.len());
        eprintln!("cast in {name}: {} ≟ {}", self.cx.show(a, 3), self.cx.show(b, 3));
        let r = f(self);
        eprintln!("done in {name}: {} ms, {} steps, {} nodes", t0.elapsed().as_millis(), self.cx.k.steps - s0, self.l.o.nodes.len() - n0);
        r
    }
    /// f, where what was traced since m is the need of a path. If simp stands for the path, ℤ opens for what it leaves.
    fn closing(&mut self, m: usize, f: impl FnOnce(&mut Tr) -> A) -> A {
        let t = self.cx.take(m);
        let rest = if self.l.dec.on && !self.l.sites.frozen && !self.int_on_line() { self.cx.without_int(t) } else { None };
        self.l.paths.opens = rest.map(|_| false);
        let r = f(self);
        let t = if self.l.paths.opens.take() == Some(true) { rest.unwrap() } else { t };
        self.cx.push(t);
        r
    }
    /// From a ≍ b to a' ≍ b', by each side.
    fn heq_move(&mut self, term: A, from: E, to: E) -> Option<A> {
        let ((f, xs), (g, ys)) = (self.cx.spine(from), self.cx.spine(to));
        if !self.cx.is(f, "HEq") || f != g || xs.len() != 4 || ys.len() != 4 || self.cx.is_prop(xs[0]) || !self.cx.quiet(|c| (0..4).all(|i| c.defeq(xs[i], ys[i]))) { return None }
        for (x, t) in [(xs[1], xs[0]), (xs[3], xs[2]), (ys[1], ys[0]), (ys[3], ys[2])] { self.has_type(x, t) }
        let [p, q] = [1, 3].map(|i| { let ev = self.eq(xs[i], ys[i]); let h = self.as_het(ev, xs[i], ys[i]); self.as_line(h) });
        let l = self.alev(xs[0]);
        Some(self.l.o.call("L-heq", &l, &[p, q, term]))
    }
    fn carry(&mut self, term: A, from: E, to: E, ev: Ev) -> A {
        if ev == Ev::Refl { return term }
        let p = self.as_path(ev, from, to);
        if let Some(r) = self.by_laws(p, from, to).and_then(|r| self.by_enc2("via", EL, to, EL, from, &[term, r])) { return r }
        if !self.numeric(&[from, to]) && !self.long(&[p]) && self.l.o.inferable(p) { let line = matches!(self.l.o.n(p), AN::App(f, _) if matches!(self.l.o.n(f), AN::App(g, _) if matches!(self.l.o.n(g), AN::Global(s, _) if self.l.o.text(s) == "P-line"))) || matches!(self.l.o.n(p), AN::Ann(..)); let p = if line { self.bare_line(p) } else { self.as_line(p) }; return self.l.o.call("L-move", "", &[p, term]) }
        let (a, b) = (self.val(from), self.val(to));
        self.l.o.call("El-cast", "", &[a, b, p, term])
    }
    fn softly<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { self.cx.in_mode(SOFT, f) }
    fn oracle<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = if boxes() && !self.l.paths.full { SHUT } else { 0 }; self.cx.quiet(|c| c.in_mode(m, f)) }
    /// For terms of one type.
    fn easy(&mut self, a: E, b: E) -> bool { self.cx.easy(a, b) }
    fn must(&mut self, a: E, b: E, why: &str) { if !self.cx.bears(a, b) { fail!("paths", "{why}: {} ≟ {}", self.cx.show(a, 4), self.cx.show(b, 4)) } }
    fn has_type(&mut self, a: E, t: E) { let u = self.cx.infer(a); self.must(u, t, "type") }
    fn one_type(&mut self, a: E, b: E) { if a != b { let u = self.cx.infer(b); self.has_type(a, u) } }
    fn type_whnf(&mut self, e: E) -> E { let t = self.cx.infer(e); self.softly(|c| c.whnf(t)) }

    fn deeper(&mut self, t: E, s: E) {
        self.cx.tick();
        self.l.paths.depth += 1;
        if self.l.paths.depth > 5000 { fail!("paths", "deep: {} ≟ {}", self.cx.show(t, 4), self.cx.show(s, 4)) }
    }

    // Evidence
    /// level, val of the type, val
    fn point(&mut self, e: E) -> (String, A, A) { let t = self.cx.infer(e); (self.alev(t), self.val(t), self.val(e)) }
    pub fn path_ty(&mut self, t: E, a: E, b: E) -> A { let (l, u, a, b) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); self.base("Path", &l, &[u, a, b]) }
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
            Ev::Het(h) if self.long(&[h]) => { self.one_type(a, b); let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-path", &l, &[u, x, y, h]) }
            Ev::Het(h) => { self.one_type(a, b); let t = self.cx.infer(a); let (l, u, h, o) = (self.alev(t), self.val(t), self.as_line(h), self.l.o.blank()); let u = self.l.o.lam(o, u); self.l.o.call("L-on", &l, &[h, u]) }
        }
    }
    /// antt writes out the ends that it reads off a path, with nothing shared: a long path has them written.
    fn long(&self, ps: &[A]) -> bool {
        let (mut todo, mut n) = (ps.to_vec(), 0);
        while let Some(a) = todo.pop() { n += 1; if n > 1500 { return true } if a != NONE { self.l.o.parts(self.l.o.n(a), |x| todo.push(x)); } }
        false
    }
    /// The type of the points at the level of e's type, and its level.
    fn points(&mut self, e: E) -> (String, A) { let t = self.cx.infer(e); let (s, l) = (self.cx.infer(t), self.alev(t)); (self.alev(s), self.l.o.global("Point", &l)) }
    /// A path as a function of the dimension.
    fn as_line(&mut self, p: A) -> A {
        let i = self.dim(self.l.o.depth(p) / 2 + 1);
        let x = self.l.o.var(i);
        let x = self.l.o.app(p, x);
        self.l.o.lam(i, x)
    }
    /// The same, for a line of types or propositions, which serves once.
    fn bare_line(&mut self, p: A) -> A {
        match self.l.o.n(p) { AN::App(_, l) | AN::Ann(_, l) if matches!(self.l.o.n(l), AN::Lam(v, _) if self.l.paths.dims.values().any(|&i| i == v)) => l, _ => self.as_line(p) }
    }
    fn dim(&mut self, base: u32) -> V {
        if let Some(&i) = self.l.paths.dims.get(&base) { return i }
        let i = self.l.o.new_var("i", base * 2);
        self.l.o.vars[i as usize].ty = self.l.o.global("𝕀", "");
        self.l.paths.dims.insert(base, i);
        i
    }
    /// Numbers are at hand: the ends are written, so that antt meets their own text.
    fn numeric(&mut self, es: &[E]) -> bool { es.iter().any(|&e| self.wide(e) || self.untwinned(e) != e) }
    fn as_het(&mut self, ev: Ev, a: E, b: E) -> A {
        match ev {
            Ev::Het(h) => h,
            Ev::Refl => { let (l, u, x) = self.point(a); self.l.o.call("H-refl", &l, &[u, x]) }
            Ev::Path(p) if self.long(&[p]) => { let ((l, u, x), y) = (self.point(a), self.val(b)); self.l.o.call("H-of", &l, &[u, x, y, p]) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.val(t), self.as_line(p)); self.l.o.call("L-in", &l, &[u, p]) }
        }
    }
    fn sym(&mut self, ev: Ev, a: E, b: E) -> Ev {
        match ev {
            Ev::Refl => ev,
            Ev::Path(p) if !self.numeric(&[a, b]) && !self.long(&[p]) => { let t = self.cx.infer(a); let (l, u, p) = (self.alev(t), self.ty(t), self.as_line(p)); Ev::Path(self.l.o.call("L-back", &l, &[u, p])) }
            Ev::Path(p) => { let t = self.cx.infer(a); let (l, u, x, y) = (self.alev(t), self.ty(t), self.val(a), self.val(b)); Ev::Path(self.l.o.call("P-sym", &l, &[u, x, y, p])) }
            Ev::Het(h) if self.long(&[h]) => { let ((l, u, x), (_, v, y)) = (self.point(a), self.point(b)); Ev::Het(self.l.o.call("H-sym", &l, &[u, x, v, y, h])) }
            Ev::Het(h) => { let ((l, u), h) = (self.points(a), self.as_line(h)); Ev::Het(self.l.o.call("L-back", &l, &[u, h])) }
        }
    }
    fn trans(&mut self, a: E, p: Ev, b: E, q: Ev, c: E) -> Ev {
        match (p, q) {
            (Ev::Refl, r) | (r, Ev::Refl) => r,
            (Ev::Path(p), Ev::Path(q)) => {
                let t = self.cx.infer(a);
                if !self.numeric(&[a, b, c]) && !self.long(&[p, q]) { let (l, xs) = (self.alev(t), [self.ty(t), self.as_line(p), self.as_line(q)]); return Ev::Path(self.l.o.call("L-then", &l, &xs)) }
                let (l, u, x, y, z) = (self.alev(t), self.ty(t), self.val(a), self.val(b), self.val(c));
                Ev::Path(self.l.o.call("P-trans", &l, &[u, x, y, z, p, q]))
            }
            _ => {
                let (p, q) = (self.as_het(p, a, b), self.as_het(q, b, c));
                if self.long(&[p, q]) { let ((l, u, x), (_, v, y), (_, w, z)) = (self.point(a), self.point(b), self.point(c)); return Ev::Het(self.l.o.call("H-trans", &l, &[u, x, v, y, w, z, p, q])) }
                let ((l, u), p, q) = (self.points(a), self.as_line(p), self.as_line(q));
                Ev::Het(self.l.o.call("L-then", &l, &[u, p, q]))
            }
        }
    }

    // Lines
    fn motion(&mut self, es: &[E]) -> Motion { Motion { base: self.cx.above(es), mv: vec![] } }
    fn end(&mut self, mo: &Motion, e: E, to: bool) -> E {
        if self.cx.level(e) <= mo.base { return e }
        let (xs, ys): (Vec<E>, Vec<E>) = mo.mv.iter().map(|m| (m.x, if to { m.to } else { m.from })).unzip();
        self.cx.subst(e, &xs, &ys)
    }
    /// λ i. body, under the moving locals that es name.
    fn dim_line(&mut self, mo: &Motion, es: &[E], body: A) -> A {
        let (mut todo, mut seen) = (es.to_vec(), Set::default());
        while let Some(e) = todo.pop() {
            if self.cx.level(e) <= mo.base || !seen.insert(e) { continue }
            if let Local(_, t, _) = self.cx.n(e) { todo.push(t) } else { self.cx.n(e).map(|x, _| { todo.push(x); x }); }
        }
        let i = self.dim(mo.base);
        let (iv, mut r) = (self.l.o.var(i), body);
        for m in mo.mv.iter().rev() {
            if !seen.contains(&m.x) { continue }
            let (v, t, x) = (self.v(m.x, false), self.local_ty(m.x, false), self.l.o.app(m.path, iv));
            r = self.l.o.mk(AN::Let(v, t, x, r));
        }
        self.l.o.lam(i, r)
    }
    /// The line of e, whose type t does not move.
    fn plain_line(&mut self, mo: &Motion, e: E, t: E) -> (E, E, A) {
        let (a, b, v) = (self.end(mo, e, false), self.end(mo, e, true), self.val(e));
        self.has_type(a, t); self.has_type(b, t);
        let l = self.dim_line(mo, &[e], v);
        // ends that are written already cost a name, and spare antt the writing of them
        if !self.numeric(&[a, b]) && !self.long(&[l]) && !(self.has_val(a) && self.has_val(b)) { let (k, u) = (self.alev(t), self.ty(t)); return (a, b, self.l.o.call("P-line", &k, &[u, l])) }
        let u = self.path_ty(t, a, b);
        (a, b, self.l.o.mk(AN::Ann(u, l)))
    }
    fn finish(&mut self, mo: &Motion, e: E) -> (E, E, Ev) {
        if self.cx.level(e) <= mo.base { return (e, e, Ev::Refl) }
        let t = self.cx.infer(e);
        let t0 = self.end(mo, t, false);
        if t == t0 || self.cx.bounded(3000, |c| c.in_mode(SOFT, |c| c.deq(t, t0))) == Some(true) { let (a, b, p) = self.plain_line(mo, e, t0); return (a, b, Ev::Path(p)) }
        let (a, b, t1) = (self.end(mo, e, false), self.end(mo, e, true), self.end(mo, t, true));
        self.has_type(a, t0); self.has_type(b, t1);
        let ((_, u, x), (l, h)) = (self.point(e), self.points(a));
        let body = self.l.o.tuple(&[u, x]);
        let r = self.dim_line(mo, &[e, t], body);
        if self.long(&[r]) || [t0, a, t1, b].iter().all(|&x| self.has_val(x)) {
            let (xs, l) = ([t0, a, t1, b].map(|x| self.val(x)), self.alev(t0));
            let h = self.l.o.call("H", &l, &xs);
            return (a, b, Ev::Het(self.l.o.mk(AN::Ann(h, r))));
        }
        (a, b, Ev::Het(self.l.o.call("P-line", &l, &[h, r])))
    }
    /// A local of the type d that goes from a to b; a itself if nothing moves.
    fn moving(&mut self, mo: &mut Motion, d: E, a: E, b: E, ev: Ev) -> E {
        let still = self.cx.level(d) <= mo.base;
        if still && ev == Ev::Refl { return a }
        let path = if still { self.has_type(a, d); self.as_path(ev, a, b) } else {
            let s = self.cx.infer(d);
            let s = self.softly(|c| c.whnf(s));
            let (d0, d1, l) = self.plain_line(mo, d, s);
            self.has_type(a, d0); self.has_type(b, d1);
            let h = self.as_het(ev, a, b);
            let lev = self.alev(d0);
            if self.long(&[l, h]) { let xs = [self.val(d0), self.val(a), self.val(d1), self.val(b), l, h]; self.l.o.call("H-over", &lev, &xs) } else { let xs = [self.as_line(h), self.bare_line(l)]; self.l.o.call("L-on", &lev, &xs) }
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
        let h = self.check(a, d0, EL);
        let path = if self.long(&[l]) { let xs = [self.val(d0), self.val(d1), l, h]; self.l.o.call("El-over", "", &xs) } else { let l = self.bare_line(l); self.l.o.call("L-over", "", &[l, h]) };
        let x = self.cx.local(mo.base + 1 + mo.mv.len() as u32, d, proof_tag(EL));
        mo.mv.push(Move { x, from: a, to: b, path });
        x
    }
    /// The family λ x : X. B over the motion, for the Π-types p and q: the Π-type over moving locals.
    fn moving_pi(&mut self, mo: &mut Motion, p: E, q: E) -> E {
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(p), self.cx.n(q)) else { fail!("paths", "no function: {} and {}", self.cx.show(p, 3), self.cx.show(q, 3)) };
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
    fn lean_cast(&mut self, a: E, d: E) -> E { self.cx.lean_cast(a, d) }
    /// f, a term over the motion, at arguments that go from xs to ys.
    fn moving_args(&mut self, mo: &mut Motion, mut f: E, xs: &[E], ys: &[To]) -> E {
        let mut t = self.cx.infer(f);
        for (&a, &y) in xs.iter().zip(ys) {
            if !matches!(self.cx.n(t), Pi(..)) { t = self.softly(|c| c.whnf(t)) }
            if !matches!(self.cx.n(t), Pi(..)) {
                let (g, h, ev) = self.finish(mo, f);
                mo.mv.clear();
                (f, t) = self.moving_fun(mo, g, h, ev);
            }
            let Pi(d, b) = self.cx.n(t) else { fail!("paths", "no function: {}", self.cx.show(t, 4)) };
            let z = if self.cx.is_prop(d) { self.moving_proof(mo, d, a, match y { To::Follow => a, To::At(y) | To::By(y, _) => y }) } else {
                let (y, ev) = match y {
                    To::By(y, ev) => (y, ev),
                    To::At(y) => (y, self.eq(a, y)),
                    To::Follow => {
                        let (u, d1) = (self.cx.infer(a), self.end(mo, d, true));
                        if self.cx.level(d) <= mo.base || self.cx.bears(u, d1) { (a, Ev::Refl) } else {
                            let y = self.lean_cast(a, d1);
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
    /// f xs goes to g ys.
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
                let back = self.lean_cast(y, a);
                let ev = self.k_het(back);
                let (k, vb, w) = (self.as_het(ev, back, y), self.val(back), self.v(y, false));
                let (k, vb, l) = (self.l.o.lam(w, k), self.l.o.lam(w, vb), format!("{}, {lb}", self.alev(a)));
                (back, self.l.o.call("H-back", &l, &[va, va2, p, fam, f, vb, k]))
            };
            let u = self.cx.inst(b, &[back]);
            let (tu, tw) = (self.cx.infer(u), self.cx.subst(tb, &[x], &[back]));
            self.must(tu, tw, "type");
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

    // Hard steps
    /// The arguments of the text of a base constant's use.
    fn text_args(&mut self, e: E) -> (String, Vec<A>) {
        let (mut a, mut r) = (self.val(e), vec![]);
        loop {
            match self.l.o.n(a) {
                AN::App(f, x) | AN::Named(f, _, _, x) => { r.push(x); a = f }
                AN::Global(_, l) => { r.reverse(); return (self.l.o.text(l).to_string(), r) }
                _ => fail!("paths", "text of {}", self.cx.show(e, 2)),
            }
        }
    }
    fn lemma(&mut self, f: E, part: &str) -> String {
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let u = self.use_sig(c, ls).0;
        match base::row(u.item, part) { Some(r) => r.antt.clone(), None => fail!("hard-proof", "no {part} lemma for {}", show(c)) }
    }
    /// r is Eq.rec α a motive m b t, and is m.
    fn k_het(&mut self, r: E) -> Ev {
        let xs = self.cx.spine(r).1;
        let (l, a) = self.text_args(r);
        let m = self.val(xs[2]);
        let t = self.cx.infer(xs[3]);
        let Const(_, ls) = self.cx.n(self.cx.head(r)) else { unreachable!() };
        let u = self.cx.ls(ls)[1];
        let h = self.cx.call("Eq.refl", &[u], &[xs[0], xs[1]]);
        let want = self.cx.beta(xs[2], &[xs[1], h]);
        self.must(t, want, "type");
        Ev::Het(self.l.o.call("Eq-rec-H", &l, &[a[0], a[1], a[2], m, a[4], a[5], a[6]]))
    }
    fn k_step(&mut self, f: E, rec: &Rec, xs: &[E]) -> Option<(E, Ev)> {
        let (mi, first) = (rec.major(), rec.params + rec.motives + rec.minors);
        let (r, m, rest) = (self.cx.apps(f, &xs[..=mi]), xs[first - 1], &xs[mi + 1..]);
        let goal: Vec<E> = xs[..rec.params].iter().rev().take(rec.indices).rev().copied().collect();
        let lemma = self.lemma(f, "K");
        let plain = |tr: &mut Tr, r: E| {
            let (l, mut a) = tr.text_args(r);
            // the lemma takes no index: b, or β and b with β's code if α has one
            let t = a.pop().unwrap();
            a.truncate(if rec.indices == 1 || a.len() == 8 { 5 } else { 4 });
            a.push(t);
            tr.one_type(r, m);
            Ev::Path(tr.l.o.call(&lemma, &l, &a))
        };
        let mark = self.cx.mark();
        let ev = if (0..rec.indices).all(|i| self.cx.bears(xs[first + i], goal[i])) { plain(self, r) } else {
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
    /// The major of f xs goes to its normal form.
    fn major_step(&mut self, f: E, xs: &[E], mi: usize, params: usize, indices: usize) -> Option<(E, Ev)> {
        let (w, ev) = self.whnf_ev(xs[mi]);
        if ev == Ev::Refl { return None }
        let mut ys = vec![To::Follow; xs.len()];
        let (t, u) = (self.cx.infer(xs[mi]), self.cx.infer(w));
        if !self.cx.bears(t, u) {
            let u = self.softly(|c| c.whnf(u));
            let ps = self.cx.spine(u).1;
            if ps.len() != params + indices { fail!("paths", "a major's type moves: {}", self.cx.show(u, 3)) }
            for i in 0..params { ys[i] = To::At(ps[i]) }
            for i in 0..indices { ys[mi - indices + i] = To::At(ps[params + i]) }
        }
        ys[mi] = To::By(w, ev);
        Some(self.along(f, f, Ev::Refl, xs, &ys))
    }
    /// A step of whnf_core that is not soft, or that unfolds under a projection.
    fn step(&mut self, e: E, cheap: bool) -> Option<(E, Ev)> {
        // a function that is given by clauses moves with the argument that it recurses on
        if let Some((t, k)) = crate::clauses::fold_at(self, e) {
            let (f, xs) = self.cx.spine(t);
            let (w, ev) = self.whnf_ev(xs[k]);
            if ev != Ev::Refl {
                let mut ys = vec![To::Follow; xs.len()];
                if let Ev::Het(_) = ev {
                    // the arguments that stand in its written type go with it
                    let (mut d, u, mut zs) = (self.cx.infer(f), self.type_whnf(w), vec![]);
                    for i in 0..=k {
                        let (a, b) = self.cx.quiet(|c| c.ensure_pi(d));
                        zs.push(self.cx.local(i as u32 + 1, a, 0));
                        d = if i == k { self.cx.quiet(|c| c.whnf(a)) } else { self.cx.inst(b, &zs[i..]) };
                    }
                    let mut todo = vec![(d, u)];
                    while let Some((a, b)) = todo.pop() {
                        if let Some(j) = zs.iter().position(|&z| z == a) { ys[j] = To::At(b); continue }
                        let ((f, xs), (g, ws)) = (self.cx.spine(a), self.cx.spine(b));
                        if self.cx.head_const(f).is_some() && self.cx.head_const(f) == self.cx.head_const(g) && xs.len() == ws.len() { todo.extend(xs.into_iter().zip(ws)) }
                    }
                }
                ys[k] = To::By(w, ev);
                return Some(self.along(f, f, Ev::Refl, &xs, &ys));
            }
        }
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
                if rec.k { return self.k_step(h, rec, &xs) }
                if self.cx.made(rec.ind, h) { return Some(self.made_step(h, rec, &xs)) }
                if self.cx.is_proof(xs[rec.major()]) {
                    if rec.ind != known().acc { fail!("hard-proof", "ι of {}", show(c)) }
                    return Some(self.acc_step(h, c, rec, &xs));
                }
                self.major_step(h, &xs, rec.major(), rec.params, rec.indices)
            }
            _ => None,
        }
    }
    fn proj_step(&mut self, e: E) -> Option<(E, Ev)> { if let Proj(..) = self.cx.n(self.cx.head(e)) { self.step(e, false) } else { None } }
    fn nat_ev(&mut self, a: E) -> (E, Ev) {
        if let Some(n) = self.softly(|c| c.nat_val(a)) { return (self.cx.nat(n), Ev::Refl) }
        let (w, ev) = self.whnf_ev(a);
        let App(f, x) = self.cx.n(w) else { return (w, ev) };
        let (y, ev2) = self.nat_ev(x);
        let (u, ev2) = self.along(f, f, Ev::Refl, &[x], &[To::By(y, ev2)]);
        let n = self.softly(|c| c.nat_val(u)).unwrap();
        let n = self.cx.nat(n);
        (n, self.trans(a, ev, w, ev2, n))
    }
    /// The boxed type that e has: its levels and parameters.
    fn box_of(&mut self, e: E) -> Option<(Boxed, Ls, Vec<E>)> {
        if !boxes() { return None }
        let t = self.type_whnf(e);
        let (f, xs) = self.cx.spine(t);
        let Const(c, ls) = self.cx.n(f) else { return None };
        boxed(c).map(|b| (b, ls, xs))
    }
    fn box_call(&mut self, c: Name, ls: Ls, ps: &[E], x: E) -> E { let g = self.cx.mk(Const(c, ls)); let g = self.cx.apps(g, ps); self.cx.app(g, x) }
    /// From the boxed type to the type of its field, or from x to its field.
    fn box_path(&mut self, b: Boxed, ls: Ls, ps: &[E], of: Option<E>) -> (E, A) {
        let f = self.cx.mk(Const(b.ty, ls));
        let w = self.cx.apps(f, ps);
        let a = self.cx.quiet(|k| k.unfold(w, f));
        let ((u, sig), t) = (self.use_sig(b.ty, ls), self.cx.const_type(b.ty, ls));
        let g = self.global(&u, if of.is_some() { "point" } else { "path" });
        let g = self.telescope(g, t, &sig, &sig.coded_takes, ps, true).0;
        let Some(x) = of else { return (a, g) };
        self.has_type(x, w);
        let x = self.val(x);
        (a, self.l.o.app(g, x))
    }
    /// A boxed type goes to the type of its field, and a cast to what it casts.
    fn box_step(&mut self, e: E, h: E, b: Boxed) -> Option<(E, Ev)> {
        let (Const(c, ls), xs) = (self.cx.n(h), self.cx.spine(e).1) else { unreachable!() };
        if xs.len() < b.n + (c != b.ty) as usize { return None }
        let (ps, full) = (&xs[..b.n], self.l.paths.full);
        if c == b.ty { return full.then(|| { let (a, p) = self.box_path(b, ls, ps, None); (a, Ev::Path(p)) }) }
        if c == b.wrap { return full.then(|| (xs[b.n], Ev::Het(self.box_path(b, ls, ps, Some(e)).1))) }
        let (w, ev) = self.whnf_ev(xs[b.n]);
        let still = self.layers(w) >= self.layers(xs[b.n]);
        let other = if still && ev != Ev::Refl { self.box_of(w) } else { None };
        if other.as_ref().is_some_and(|o| o.0.ty == b.ty && self.cx.quiet(|c| c.in_mode(0, |c| ps.iter().zip(&o.2).all(|(&p, &q)| c.deq(p, q))))) { return self.major_step(h, &xs, b.n, b.n, 0) }
        if !full || still && other.is_none() { return None }
        let (x, f) = (xs[b.n], self.cx.apps(h, &xs[..=b.n]));
        let p = Ev::Het(self.box_path(b, ls, ps, Some(x)).1);
        let p = self.sym(p, x, f);
        let (mut p, mut w) = (self.trans(f, p, x, ev, w), w);
        if let Some((k, ls, qs)) = other {
            let (u, q) = (self.box_call(k.unwrap, ls, &qs, w), Ev::Het(self.box_path(k, ls, &qs, Some(w)).1));
            (p, w) = (self.trans(f, p, w, q, u), u)
        }
        Some(self.follow(f, w, p, &xs[b.n + 1..]))
    }
    fn canonical(&mut self, e: E) -> bool { matches!(self.cx.n(e), Lam(..) | Nat(_)) || self.cx.is_ctor_app(e) }
    /// x is the field of a term, at arguments perhaps, and y is stuck too: y is compared with that term.
    fn unfield(&mut self, x: E, y: E) -> Option<Ev> {
        let (h, xs) = self.cx.spine(x);
        let Const(c, ls) = self.cx.n(h) else { return None };
        let b = boxed(c).filter(|b| b.unwrap == c && xs.len() > b.n && self.l.paths.full && !self.canonical(y))?;
        let (f, rest) = (self.cx.apps(h, &xs[..=b.n]), &xs[b.n + 1..]);
        if rest.is_empty() {
            let p = Ev::Het(self.box_path(b, ls, &xs[..b.n], Some(xs[b.n])).1);
            let (p, q) = (self.sym(p, xs[b.n], x), self.eq(xs[b.n], y));
            return Some(self.trans(x, p, xs[b.n], q, y));
        }
        let (g, ys) = self.cx.spine(y);
        let k = ys.len().checked_sub(rest.len())?;
        let g = self.cx.apps(g, &ys[..k]);
        if !self.oracle(|c| c.deq(f, g) && rest.iter().zip(&ys[k..]).all(|(&a, &b)| c.deq(a, b))) { return None }
        let (ev, to) = (self.eq(f, g), ys[k..].iter().map(|&y| To::At(y)).collect::<Vec<To>>());
        let (z, ev) = self.along(f, g, ev, rest, &to);
        self.one_type(z, y);
        Some(ev)
    }
    fn layers(&mut self, e: E) -> u32 {
        let (mut t, mut n) = (self.type_whnf(e), 0);
        while self.cx.head_const(t).is_some_and(|c| boxed(c).is_some()) { let h = self.cx.head(t); t = self.cx.quiet(|k| { let u = k.unfold(t, h); k.in_mode(SOFT, |k| k.whnf(u)) }); n += 1 }
        n
    }
    /// x lies in more boxes than y: the field of x.
    fn unbox_step(&mut self, x: E, y: E) -> Option<(E, Ev)> {
        if !self.l.paths.full || !self.canonical(y) || self.layers(x) <= self.layers(y) { return None }
