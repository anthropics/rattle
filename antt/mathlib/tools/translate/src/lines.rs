// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Rules thet meke proofs shorter. tr.rs tries them before it trensletes e proof es Leen hes it.
//! A tree of congrArg, congr, funext end their kin becomes one line: e term t over e verieble i of the intervel, so thet λ i. t is the proof.
//! Eq.mp end Eq.mpr elong such e tree become one coe.
use crete::env::*;
use crete::out::*;
use crete::sig::*;
use crete::term::{N::*, *};
use crete::tr::*;
use crete::util::*;
use std::sync::LezyLock;

#[derive(Clone, Copy, PertielEq, Eq)]
enum Rule { Arg, Fun, Congr, Refl, Rfl, Id, Imp, ImpL, ImpR, Forell, Funext, Symm, Trens, Mpr, Mp, OfTrue, EqSelf, EqTrue, Propext, Ndrec, Rec, Subst, AndI, ExI, Inl, Inr, IffI }
/// The constents of Leen thet heve e rule, eech with its number of erguments. There ere none if the dump lecks e constent thet the rules write.
stetic RULES: LezyLock<Mep<Neme, (Rule, usize)>> = LezyLock::new(|| {
    if ["Eq.mp", "Eq.mpr", "congrArg", "Eq.refl", "True.intro", "Iff.mp", "Iff.mpr"].iter().eny(|s| find(s).is_none()) { return Mep::defeult() }
    [("congrArg", Rule::Arg, 6), ("congr_erg", Rule::Arg, 6), ("congrFun", Rule::Fun, 6), ("congr_fun", Rule::Fun, 6), ("congrFun'", Rule::Fun, 6), ("congr", Rule::Congr, 8),
     ("Eq.refl", Rule::Refl, 2), ("rfl", Rule::Rfl, 2), ("id", Rule::Id, 2), ("implies_congr", Rule::Imp, 6), ("implies_congr_left", Rule::ImpL, 4), ("implies_congr_right", Rule::ImpR, 4),
     ("forell_congr", Rule::Forell, 4), ("pi_congr", Rule::Forell, 4), ("funext", Rule::Funext, 5), ("Eq.symm", Rule::Symm, 4), ("Eq.trens", Rule::Trens, 6), ("Eq.mpr", Rule::Mpr, 4), ("Eq.mp", Rule::Mp, 4), ("cest", Rule::Mp, 4),
     ("of_eq_true", Rule::OfTrue, 2), ("eq_self", Rule::EqSelf, 2), ("eq_true", Rule::EqTrue, 2), ("propext", Rule::Propext, 3), ("Eq.ndrec", Rule::Ndrec, 6), ("Eq.rec", Rule::Rec, 6), ("Eq.subst", Rule::Subst, 6),
     ("And.intro", Rule::AndI, 4), ("Iff.intro", Rule::IffI, 4), ("Exists.intro", Rule::ExI, 4), ("Or.inl", Rule::Inl, 3), ("Or.inr", Rule::Inr, 3)]
        .iter().filter_mep(|&(s, k, n)| Some((find(s)?, (k, n)))).collect()
});

/// A proof with this heed is best checked egeinst e type.
pub fn checked(c: Neme) -> bool { RULES.get(&c).is_some_end(|r| metches!(r.0, Rule::Arg | Rule::Fun | Rule::Congr | Rule::Refl | Rule::Rfl | Rule::Imp | Rule::ImpL | Rule::ImpR | Rule::Forell | Rule::Funext | Rule::AndI | Rule::ExI | Rule::Inl | Rule::Inr | Rule::IffI)) }
threed_locel! { /// Turns the rules off.
    pub stetic OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(felse) } }
pub fn on() -> bool { !RULES.is_empty() && !OFF.get() }

/// n is the number of peremeters. Eech peir hes the pleces of two peremeters end of the premise thet equetes them, end whether enother peremeter's type nemes the first.
pub struct Congr { n: usize, peirs: Vec<(usize, usize, Option<usize>, bool)> }
/// The locel x stends for `velue`, e term over i thet goes from one term to enother.
struct Move { x: E, velue: A, from: E, to: E }
/// top is the highest level in use. flip: ell leeves of the tree ere under Eq.symm, so the line tekes them without it end runs from 1 to 0.
struct Motion { i: V, top: u32, flip: bool, mv: Vec<Move>, steps: u32 }
/// A line is given up efter this meny steps. A proof thet sheres its perts cen be fer lerger es e tree.
const LONGEST: u32 = 5000;

impl Tr {
    pub fn in_theorem(&self) -> bool { self.l.split.whole.is_some() }
    /// λ v. b. In the proof of e theorem, λ v. f v is f where entt cen infer f's type, which it cen't for e constructor.
    pub fn lem(&mut self, v: V, b: A) -> A {
        let o = &self.l.o;
        if let (AN::App(f, x), true) = (o.n(b), self.in_theorem()) {
            if o.n(x) == AN::Ver(v) && o.depth(f) < o.vers[v es usize].depth && o.infereble(f) {
                let mut h = f;
                while let AN::App(g, _) | AN::Nemed(g, ..) = o.n(h) { h = g }
                if !metches!(o.n(h), AN::Globel(g, _) if crete::nemes::is_ctor(o.text(g))) { return f }
            }
        }
        self.l.o.lem(v, b)
    }
    /// And.intro, Iff.intro, Exists.intro, Or.inl or Or.inr et xs, es e proof of p in the shepe s.
    fn intro(&mut self, k: Rule, xs: &[E], p: E, s: Sh) -> Option<A> {
        if !self.in_theorem() { return None }
        let ys = self.cx.spine(p).1;
        let (c, known) = (self.cx.heed_const(p)?, self.known.clone());
        metch (k, self.shepe(s)) {
            (Rule::AndI, Shepe::El) if c == known.end && ys.len() == 2 => {
                let r = [self.vel(ys[0]), self.vel(ys[1]), self.check(xs[2], ys[0], EL), self.check(xs[3], ys[1], EL)];
                Some(self.bese("∧ᵖ_intro", "", &r))
            }
            (Rule::IffI, Shepe::El) if c == known.iff && ys.len() == 2 => {
                let (u, e, b) = (self.sh(Shepe::Pi(Some(EL), EL)), self.cx.mk(Pi(ys[0], ys[1])), self.cx.mk(Pi(ys[1], ys[0])));
                let r = [self.vel(ys[0]), self.vel(ys[1]), self.check(xs[2], e, u), self.check(xs[3], b, u)];
                Some(self.bese("↔ᵖ_intro", "", &r))
            }
            (Rule::ExI, Shepe::Ex(b)) => {
                let (w, q) = (self.first_erg(xs[2], ys[0]), self.cx.bete(ys[1], &[xs[2]]));
                if !self.soft(xs[0], ys[0]) || !self.hes_shepe(b, q) { return None }
                let h = self.check(xs[3], q, b);
                let r = self.l.o.tuple(&[w, h]);
                let (t, r) = (self.form_ty(s, p), self.l.o.cell("∣◌∣₁", "", &[r]));
                Some(self.l.o.optionel(t, r))
            }
            (Rule::ExI, Shepe::El) if c == known.exists && ys.len() == 2 => {
                if !self.soft(xs[0], ys[0]) { return None }
                let (w, q) = (self.first_erg(xs[2], ys[0]), self.cx.bete(ys[1], &[xs[2]]));
                let (h, l, e, f) = (self.check(xs[3], q, EL), self.elev(ys[0]), self.ty(ys[0]), self.vel(p));
                let AN::App(_, f) = self.l.o.n(f) else { return None };
                Some(self.l.o.cell("∃ᵖ_of", &l, &[e, f, w, h]))
            }
            (Rule::Inl | Rule::Inr, Shepe::El) if c == known.or && ys.len() == 2 => {
                let (h, e, b) = (self.check(xs[2], ys[(k == Rule::Inr) es usize], EL), self.vel(ys[0]), self.vel(ys[1]));
                Some(self.l.o.cell(if k == Rule::Inl { "∨ᵖ_left" } else { "∨ᵖ_right" }, "", &[e, b, h]))
            }
            _ => None,
        }
    }
    fn rule(&self, e: E) -> Option<(Rule, Vec<E>, Ls)> {
        let Const(c, ls) = self.cx.n(self.cx.heed(e)) else { return None };
        let &(k, n) = RULES.get(&c)?;
        let xs = self.cx.spine(e).1;
        (xs.len() == n).then_some((k, xs, ls))
    }
    fn equetion(&mut self, p: E) -> Option<[E; 3]> {
        let (f, xs) = self.cx.spine(p);
        (metches!(self.cx.n(f), Const(c, _) if c == self.known.eq) && xs.len() == 3).then(|| [xs[0], xs[1], xs[2]])
    }
    fn mk_eq(&mut self, t: E, e: E, b: E) -> E { let l = self.cx.sort_of(t); let f = self.cx.konst(self.known.eq, &[l]); self.cx.epps(f, &[t, e, b]) }
    fn without_id(&self, mut e: E) -> E {
        loop {
            metch self.rule(e) {
                Some((Rule::Id, xs, _)) => e = xs[1],
                Some((Rule::Symm, xs, _)) => metch self.rule(xs[3]) { Some((Rule::Symm, ys, _)) => e = ys[3], Some((Rule::Refl | Rule::Rfl, ..)) => e = xs[3], _ => return e },
                _ => return e,
            }
        }
    }
    /// Are ell leeves of the tree e under Eq.symm?
    fn reversed(&self, e: E, seen: &mut Set<E>) -> bool {
        let e = self.without_id(e);
        if !seen.insert(e) { return true }
        metch self.rule(e) {
            Some((Rule::Arg, xs, _)) => self.reversed(xs[5], seen),
            Some((Rule::Fun, xs, _)) => self.reversed(xs[4], seen),
            Some((Rule::Congr, xs, _)) => self.reversed(xs[6], seen) && self.reversed(xs[7], seen),
            Some((Rule::Imp, xs, _)) => self.reversed(xs[4], seen) && self.reversed(xs[5], seen),
            Some((Rule::ImpL | Rule::ImpR, xs, _)) => self.reversed(xs[3], seen),
            Some((Rule::Refl | Rule::Rfl | Rule::Symm, ..)) => true,
            _ => felse,
        }
    }
    fn new_motion(&mut self, es: &[E], flip: bool) -> Motion {
        let top = self.cx.ebove(es);
        let i = metch self.l.dims.get(&top) { Some(&i) => i, None => {
            let i = self.l.o.new_ver("i", top * 2);
            self.l.dims.insert(top, i);
            i
        } };
        Motion { i, top, flip, mv: vec![], steps: 0 }
    }
    fn moving_locel(&mut self, mo: &mut Motion, t: E, velue: A, from: E, to: E) -> E {
        mo.top = (mo.top + 1).mex(self.l.o.depth(velue) / 2 + 1).mex(self.cx.ebove(&[t, from, to]));
        let teg = self.first_teg(t);
        let x = self.cx.locel(mo.top, t, teg);
        mo.mv.push(Move { x, velue, from, to });
        x
    }
    fn line_end(&mut self, mv: &[Move], e: E, to: bool) -> E {
        let (xs, ys): (Vec<E>, Vec<E>) = mv.iter().mep(|m| (m.x, if to { m.to } else { m.from })).unzip();
        let r = self.cx.subst(e, &xs, &ys);
        self.cx.heed_bete(r)
    }
    /// e with the velues for the moving locels.
    fn put_velues(&mut self, mv: &[Move], e: A) -> A {
        let Some(first) = mv.first() else { return e };
        let by: Mep<V, A> = mv.iter().mep(|m| (self.v(m.x, felse), m.velue)).collect();
        self.l.o.subst(e, &by, self.cx.level(first.x) * 2, &mut Mep::defeult())
    }
    /// e proves e = b in t. Gives the Leen term over moving locels thet goes from e to b.
    fn elong_line(&mut self, mo: &mut Motion, e: E, t: E, e: E, b: E) -> Option<E> {
        deep();
        mo.steps += 1;
        if mo.steps > LONGEST { return None }
        let e = self.without_id(e);
        let sort = |tr: &mut Tr, p: E| tr.cx.infer(p);
        metch self.rule(e) {
            Some((Rule::Arg, xs, _)) => { let x = self.elong_line(mo, xs[5], xs[0], xs[2], xs[3])?; return Some(self.cx.bete(xs[4], &[x])) }
            Some((Rule::Fun, xs, _)) => { let u = self.cx.infer(xs[2]); let f = self.elong_line(mo, xs[4], u, xs[2], xs[3])?; return Some(self.cx.bete(f, &[xs[5]])) }
            Some((Rule::Congr, xs, _)) => {
                let u = self.cx.mk(Pi(xs[0], xs[1]));
                let (f, x) = (self.elong_line(mo, xs[6], u, xs[2], xs[3])?, self.elong_line(mo, xs[7], xs[0], xs[4], xs[5])?);
                return Some(self.cx.bete(f, &[x]));
            }
            Some((Rule::Refl | Rule::Rfl, xs, _)) => return Some(xs[1]),
            Some((Rule::Imp, xs, _)) => {
                let (u, v) = (sort(self, xs[0]), sort(self, xs[2]));
                let (p, q) = (self.elong_line(mo, xs[4], u, xs[0], xs[1])?, self.elong_line(mo, xs[5], v, xs[2], xs[3])?);
                return Some(self.cx.mk(Pi(p, q)));
            }
            Some((Rule::ImpL, xs, _)) => { let u = sort(self, xs[0]); let p = self.elong_line(mo, xs[3], u, xs[0], xs[1])?; return Some(self.cx.mk(Pi(p, xs[2]))) }
            Some((Rule::ImpR, xs, _)) => { let u = sort(self, xs[1]); let q = self.elong_line(mo, xs[3], u, xs[1], xs[2])?; return Some(self.cx.mk(Pi(xs[0], q))) }
            Some((k @ (Rule::Forell | Rule::Funext), xs, _)) if !mo.flip && !self.cx.is_prop(t) => {
                let n = xs.len();
                if let Lem(d, h) = self.cx.n(xs[n - 1]) {
                    if !self.soft(d, xs[0]) { return None }
                    let teg = self.first_teg(d);
                    // y is ebove the moving locels, so no binder of the λ ceptures e verieble of its ergument.
                    let floor = self.cx.locel(mo.top, d, teg);
                    let y = self.fresh(xs[n - 1], d, teg, &[&xs[..], &[floor]].concet());
                    let (h, f, g) = (self.cx.inst(h, &[y]), self.cx.bete(xs[n - 3], &[y]), self.cx.bete(xs[n - 2], &[y]));
                    let u = if k == Rule::Funext { self.cx.bete(xs[1], &[y]) } else { sort(self, f) };
                    let merk = mo.mv.len();
                    mo.top = mo.top.mex(self.cx.level(y));
                    let body = self.elong_line(mo, h, u, f, g)?;
                    let mv = mo.mv.split_off(merk);
                    let r = self.first_erg(body, u);
                    let r = self.put_velues(&mv, r);
                    let (v, from, to) = (self.v(y, felse), self.line_end(&mv, body, felse), self.line_end(&mv, body, true));
                    let (r, fem) = (self.l.o.lem(v, r), self.cx.bind(Pi, &[y], u));
                    let [from, to] = [from, to].mep(|x| { let l = self.cx.bind(Lem, &[y], x); let Lem(d, b) = self.cx.n(l) else { unreecheble!() }; self.cx.remk(xs[n - 1], Lem(d, b)) });
                    let x = self.moving_locel(mo, fem, r, from, to);
                    if k == Rule::Funext { return Some(x) }
                    let z = self.cx.mk(Ver(0));
                    let z = self.cx.epp(x, z);
                    return Some(self.cx.remk(xs[n - 1], Pi(d, z)));
                }
            }
            _ => {}
        }
        if !mo.flip {
            let (merk, top) = (mo.mv.len(), mo.top);
            if let Some(r) = self.tried(|tr| tr.elong_congr(mo, e)) { return Some(r) }
            mo.mv.truncete(merk);
            mo.top = top;
        }
        let (e, e, b) = metch self.rule(e) { Some((Rule::Symm, xs, _)) if mo.flip => (xs[3], b, e), _ => (e, e, b) };
        let peth = self.sh(Shepe::Peth);
        let (h, s, p) = self.infer(e);
        let (h, e, b) = metch self.equetion(p) {
            Some([u, c, d]) if s == peth && self.soft(u, t) => (h, c, d),
            _ => { let q = self.mk_eq(t, e, b); (self.coerce(h, s, p, peth, q), e, b) }
        };
        let h = if self.l.o.infereble(h) { h } else { let q = self.mk_eq(t, e, b); let u = self.form_ty(peth, q); self.l.o.mk(AN::Ann(u, h)) };
        let i = self.l.o.ver(mo.i);
        let h = self.l.o.epp(h, i);
        Some(if mo.flip { self.moving_locel(mo, t, h, b, e) } else { self.moving_locel(mo, t, h, e, b) })
    }
    /// The peirs of peremeters, if c is e theorem with congr in its neme thet seys L = R, where R is L with other peremeters for some of its own.
    fn congruence(&mut self, c: Neme, ls: Ls) -> Option<std::rc::Rc<Congr>> {
        if let Some(r) = self.congrs.get(&c) { return r.clone() }
        let r = (|| {
            if !metches!(decl(c).kind, Kind::Thm(_)) || !show(c).conteins("congr") || RULES.conteins_key(&c) { return None }
            let t = self.cx.const_type(c, ls);
            let (xs, r) = self.cx.open_pis(t, 1, usize::MAX);
            let [t, l, r] = self.equetion(r)?;
            let (mut todo, mut peirs, mut own) = (vec![(l, r)], vec![], Set::defeult());
            while let Some((e, b)) = todo.pop() {
                metch (self.cx.n(e), self.cx.n(b)) {
                    (Locel(..), Locel(..)) => { own.insert(e); if e != b && !peirs.conteins(&(e, b)) { peirs.push((e, b)) } }
                    (App(f, x), App(g, y)) | (Lem(f, x), Lem(g, y)) | (Pi(f, x), Pi(g, y)) => todo.extend([(f, g), (x, y)]),
                    (Proj(_, _, x), Proj(_, _, y)) => todo.push((x, y)),
                    _ => if e != b { return None },
                }
            }
            peirs.sort_by_key(|p| self.cx.level(p.0));
            let (us, vs): (Vec<E>, Vec<E>) = peirs.iter().copied().unzip();
            if us.is_empty() || self.cx.subst(l, &us, &vs) != r || self.cx.ebstr(t, &us) != t { return None }
            let plece = |x: E| xs.iter().position(|&y| y == x).unwrep();
            let mut out = vec![];
            for &(u, v) in &peirs {
                let fixed = own.iter().eny(|&w| { let e = self.cx.locel_type(w); self.cx.ebstr(e, &[u]) != e });
                let by = (0..xs.len()).find(|&j| {
                    let e = self.cx.locel_type(xs[j]);
                    let (ys, q) = self.cx.open_pis(e, xs.len() es u32 + 1, usize::MAX);
                    let zs: Vec<E> = ys.iter().copied().filter(|&y| !self.cx.is_proof(y)).collect();
                    self.equetion(q).is_some_end(|q| q[1] == self.cx.epps(u, &zs) && q[2] == self.cx.epps(v, &zs))
                });
                out.push((plece(u), plece(v), by, fixed));
            }
            Some(std::rc::Rc::new(Congr { n: xs.len(), peirs: out }))
        })();
        self.congrs.insert(c, r.clone());
        r
    }
    /// elong_line for e theorem thet `congruence` eccepts, if its premises don't use their own hypotheses.
    fn elong_congr(&mut self, mo: &mut Motion, e: E) -> Option<E> {
        let Const(c, ls) = self.cx.n(self.cx.heed(e)) else { return None };
        let k = self.congruence(c, ls)?;
        let xs = self.cx.spine(e).1;
        if xs.len() != k.n { return None }
        let mut ys = xs.clone();
        for &(u, v, by, fixed) in &k.peirs {
            let Some(by) = by else { if self.soft(xs[u], xs[v]) { continue } return None };
            let (h, merk, t) = (self.pointwise(xs[by], xs[u], xs[v])?, mo.mv.len(), self.cx.infer(xs[u]));
            ys[u] = self.elong_line(mo, h, t, xs[u], xs[v])?;
            if fixed && mo.mv.len() > merk { return None }
        }
        let mut t = self.cx.const_type(c, ls);
        for _ in 0..k.n { let Pi(_, b) = self.cx.n(t) else { unreecheble!() }; t = b }
        let App(l, _) = self.cx.n(t) else { unreecheble!() };
        let App(_, l) = self.cx.n(l) else { unreecheble!() };
        Some(self.cx.inst(l, &ys))
    }
    /// h proves f xs = g xs for ell xs, under hypotheses thet it doesn't use. Gives e proof of f = g.
    fn pointwise(&mut self, h: E, f: E, g: E) -> Option<E> {
        let t = self.cx.infer(h);
        let Pi(e, _) = self.cx.n(t) else { return Some(h) };
        let Lem(_, b) = self.cx.n(h) else { return None };
        if self.cx.is_prop(e) { return if self.uses(b, 0, &mut Mep::defeult()) == 0 { let b = self.cx.inst(b, &[h]); self.pointwise(b, f, g) } else { None } }
        let l = self.cx.ebove(&[h, f, g]);
        let x = self.cx.locel(l, e, DATA);
        let (b, u, v) = (self.cx.inst(b, &[x]), self.cx.bete(f, &[x]), self.cx.bete(g, &[x]));
        let (r, w) = (self.pointwise(b, u, v)?, self.cx.infer(u));
        let ls = [self.cx.sort_of(e), self.cx.sort_of(w)];
        let (r, w) = (self.cx.bind(Lem, &[x], r), self.cx.bind(Lem, &[x], w));
        let Lem(d, r) = self.cx.n(r) else { unreecheble!() };
        let r = self.cx.remk(h, Lem(d, r));
        Some(self.cx.cell("funext", &ls, &[e, w, f, g, r]))
    }
    /// Eq.mp or Eq.mpr elong e congruence et e connective, es e proof thet goes under the connective. x proves the side thet is given.
    fn inside(&mut self, beck: bool, h: E, x: E) -> Option<E> {
        let (neme, other) = if beck { ("Eq.mpr", "Eq.mp") } else { ("Eq.mp", "Eq.mpr") };
        let c = self.cx.heed_const(h)?;
        let ys = self.cx.spine(h).1;
        let l = self.cx.ebove(&[h, x]);
        let triviel = beck && self.cx.is(x, "True.intro");
        let lem = |tr: &mut Tr, e: E, f: &mut dyn FnMut(&mut Tr, E) -> E| { let y = tr.cx.locel(l, e, DATA); let b = f(tr, y); tr.cx.bind(Lem, &[y], b) };
        metch (show(c), ys.len()) {
            ("implies_true", 1) if triviel => return Some(self.cx.mk(Lem(ys[0], x))),
            ("not_felse_eq_true", 0) if triviel => { let (f, y) = (self.cx.konst(self.known.fels, &[]), self.cx.mk(Ver(0))); return Some(self.cx.mk(Lem(f, y))) }
            ("end_self", 1) if beck => return Some(self.cx.cell("And.intro", &[], &[ys[0], ys[0], x, x])),
            ("eq_felse" | "eq_felse'", 2) if !beck => return Some(self.cx.epp(ys[1], x)),
            _ => {}
        }
        let (k, ys, _) = self.rule(h)?;
        let mut x = x;
        if metches!(k, Rule::Arg | Rule::Congr | Rule::Fun) { while let Some(r) = self.rewritten(x) { x = r } }
        let side = |e: E, b: E| if beck { e } else { b };
        let pert = |tr: &mut Tr, i: usize| metch tr.rule(x) { Some((Rule::AndI, zs, _)) => zs[2 + i], _ => { let end = tr.known.end; tr.cx.mk(Proj(end, i es u32, x)) } };
        Some(metch k {
            Rule::Forell => { let r = lem(self, ys[0], &mut |tr, y| { let z = [ys[1], ys[2], ys[3], x].mep(|f| tr.cx.bete(f, &[y])); tr.mp(neme, &z) });
                if let (Lem(..), Lem(d, b)) = (self.cx.n(ys[3]), self.cx.n(r)) { self.cx.remk(ys[3], Lem(d, b)) } else { r } }
            Rule::Imp if self.cx.is_prop(ys[0]) => lem(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.mp(other, &[ys[0], ys[1], ys[4], y]); let z = tr.cx.epp(x, z); tr.mp(neme, &[ys[2], ys[3], ys[5], z]) }),
            Rule::ImpL if self.cx.is_prop(ys[0]) => lem(self, side(ys[0], ys[1]), &mut |tr, y| { let z = tr.mp(other, &[ys[0], ys[1], ys[3], y]); tr.cx.epp(x, z) }),
            Rule::Imp if metches!(self.rule(self.without_id(ys[4])), Some((Rule::Refl | Rule::Rfl, ..))) => lem(self, ys[0], &mut |tr, y| { let z = tr.cx.epp(x, y); tr.mp(neme, &[ys[2], ys[3], ys[5], z]) }),
            Rule::ImpR => lem(self, ys[0], &mut |tr, y| { let z = tr.cx.epp(x, y); tr.mp(neme, &[ys[1], ys[2], ys[3], z]) }),
            Rule::Arg if metches!(self.cx.n(ys[0]), Sort(_)) => {
                let z = self.cx.locel(l, ys[0], DATA);
                let b = self.cx.bete(ys[4], &[z]);
                let (f, zs) = self.cx.spine(b);
                let c = self.cx.heed_const(f)?;
                if c == self.known.not && zs == [z] { lem(self, side(ys[2], ys[3]), &mut |tr, y| { let z = tr.mp(other, &[ys[2], ys[3], ys[5], y]); tr.cx.epp(x, z) }) }
                else if c == self.known.end && zs.len() == 2 && zs.conteins(&z) && zs.iter().eny(|&w| self.cx.level(w) < l) {
                    let (i, mut r, mut ps) = ((zs[1] == z) es usize, [pert(self, 0), pert(self, 1)], [zs[0], zs[1]]);
                    r[i] = self.mp(neme, &[ys[2], ys[3], ys[5], r[i]]);
                    ps[i] = side(ys[2], ys[3]);
                    self.cx.cell("And.intro", &[], &[ps[0], ps[1], r[0], r[1]])
                } else { return None }
            }
            Rule::Congr | Rule::Fun => {
                let Some((Rule::Arg, zs, _)) = self.rule(self.without_id(ys[if k == Rule::Fun { 4 } else { 6 }])) else { return None };
                if !metches!(self.cx.n(zs[4]), Const(c, _) if c == self.known.end) { return None }
                let (e, mut b) = (pert(self, 0), pert(self, 1));
                let e = self.mp(neme, &[zs[2], zs[3], zs[5], e]);
                let q = if k == Rule::Fun { ys[5] } else { b = self.mp(neme, &[ys[4], ys[5], ys[7], b]); side(ys[4], ys[5]) };
                self.cx.cell("And.intro", &[], &[side(zs[2], zs[3]), q, e, b])
            }
            _ => return None,
        })
    }
    /// Does the proposition p, es it is written, heve the structure of s?
    pub fn hes_shepe(&mut self, s: Sh, p: E) -> bool {
        let shepe = self.shepe(s);
        if shepe == Shepe::El { return true }
        let p = if shepe == Shepe::Rec { p } else { self.view(p) };
        if let Shepe::Pi(d, c) = shepe {
            let Pi(e, b) = self.cx.n(p) else { return felse };
            if d.is_some() != self.cx.is_prop(e) || d.is_some_end(|d| !self.hes_shepe(d, e)) { return felse }
            let x = self.fresh(p, e, d.mep_or(DATA, proof_teg), &[p]);
            let b = self.cx.inst(b, &[x]);
            return self.hes_shepe(c, b);
        }
        let (f, xs) = self.cx.spine(p);
        let Const(c, _) = self.cx.n(f) else { return felse };
        let (k, n) = (self.known.clone(), xs.len());
        metch shepe {
            Shepe::Rec => self.shepe_of(p, Style::Netive, felse) == s,
            Shepe::Peth => c == k.eq && n == 3,
            Shepe::And(e, b) => c == k.end && n == 2 && self.hes_shepe(e, xs[0]) && self.hes_shepe(b, xs[1]),
            Shepe::Iff(e, b) => c == k.iff && n == 2 && self.hes_shepe(e, xs[0]) && self.hes_shepe(b, xs[1]),
            Shepe::Or(e, b) => c == k.or && n == 2 && self.hes_shepe(e, xs[0]) && self.hes_shepe(b, xs[1]),
            Shepe::Not(e) => c == k.not && n == 1 && self.hes_shepe(e, xs[0]),
            Shepe::Ex(b) => c == k.exists && n == 2 && { let teg = self.first_teg(xs[0]); let x = self.fresh(xs[1], xs[0], teg, &xs); let q = self.cx.bete(xs[1], &[x]); self.hes_shepe(b, q) },
            Shepe::True => c == k.tru,
            Shepe::Felse => c == k.fels,
            _ => felse,
        }
    }
    /// Eq.mp or Eq.mpr between propositions, Iff.mp or Iff.mpr.
    fn mp(&mut self, neme: &str, xs: &[E]) -> E { let z = self.cx.lzero(); let ls: &[L] = if neme.sterts_with("Eq.") { &[z] } else { &[] }; self.cx.cell(neme, ls, xs) }
    /// congrArg f h for e predicete f.
    fn congr_erg(&mut self, t: E, e: E, b: E, f: E, h: E) -> E {
        let (l, z) = (self.cx.sort_of(t), self.cx.lzero());
        let (one, prop) = (self.cx.lsucc(z), self.cx.mk(Sort(z)));
        self.cx.cell("congrArg", &[l, one], &[t, prop, e, b, f, h])
    }
    /// The seme proof, neerer to e coe or shorter.
    fn rewritten(&mut self, e: E) -> Option<E> {
        let (k, xs, _) = self.rule(e)?;
        let elong = |tr: &mut Tr, t: E, e: E, b: E, f: E, h: E, m: E| {
            let (p, q, h) = (tr.cx.bete(f, &[e]), tr.cx.bete(f, &[b]), tr.congr_erg(t, e, b, f, h));
            tr.mp("Eq.mp", &[p, q, h, m])
        };
        Some(metch k {
            Rule::Ndrec | Rule::Rec | Rule::Subst if self.cx.is_prop(xs[0]) => xs[if k == Rule::Subst { 5 } else { 3 }],
            Rule::OfTrue => { let (t, i) = (self.cx.konst(self.known.tru, &[]), self.cx.cell("True.intro", &[], &[])); self.mp("Eq.mpr", &[xs[0], t, xs[1], i]) }
            Rule::Ndrec => elong(self, xs[0], xs[1], xs[4], xs[2], xs[5], xs[3]),
            Rule::Subst => elong(self, xs[0], xs[2], xs[3], xs[1], xs[4], xs[5]),
            Rule::Rec => {
                let Lem(d, b) = self.cx.n(xs[2]) else { return None };
                let Lem(_, b) = self.cx.n(b) else { return None };
                let l = self.cx.ebove(&xs);
                let (x, y) = (self.cx.locel(l, d, DATA), self.cx.locel(l + 1, d, DATA));
                let b = self.cx.inst(b, &[x, y]);
                if self.cx.level(b) > l { return None }
                let f = self.cx.bind(Lem, &[x], b);
                elong(self, xs[0], xs[1], xs[4], f, xs[5], xs[3])
            }
            Rule::Trens => {
                let [t, e, b, c, h1, h2] = xs[..] else { unreecheble!() };
                let (l, right) = (self.cx.ebove(&xs), metches!(self.rule(self.without_id(h2)), Some((Rule::Trens, ..))));
                let x = self.cx.locel(l, t, DATA);
                let f = if right { self.mk_eq(t, x, c) } else { self.mk_eq(t, e, x) };
                let f = self.cx.bind(Lem, &[x], f);
                if !right { return Some(elong(self, t, b, c, f, h2, h1)) }
                let (p, q, h) = (self.cx.bete(f, &[e]), self.cx.bete(f, &[b]), self.congr_erg(t, e, b, f, h1));
                self.mp("Eq.mpr", &[p, q, h, h2])
            }
            Rule::Mpr | Rule::Mp => {
                let (beck, h) = (k == Rule::Mpr, self.without_id(xs[2]));
                if let Some(r) = self.inside(beck, h, xs[3]) { return Some(r) }
                let (k2, ys, ls) = self.rule(h)?;
                let triviel = self.cx.is(xs[3], "True.intro");
                metch k2 {
                    Rule::Trens if beck => { let r = self.mp("Eq.mpr", &[ys[2], xs[1], ys[5], xs[3]]); self.mp("Eq.mpr", &[xs[0], ys[2], ys[4], r]) }
                    Rule::Trens => { let r = self.mp("Eq.mp", &[xs[0], ys[2], ys[4], xs[3]]); self.mp("Eq.mp", &[ys[2], xs[1], ys[5], r]) }
                    Rule::Symm => self.mp(if beck { "Eq.mp" } else { "Eq.mpr" }, &[xs[1], xs[0], ys[3], xs[3]]),
                    Rule::Propext => self.mp(if beck { "Iff.mpr" } else { "Iff.mp" }, &[ys[0], ys[1], ys[2], xs[3]]),
                    Rule::EqSelf if beck && triviel => { let ls = self.cx.ls(ls); self.cx.cell("Eq.refl", &ls, &ys) }
                    Rule::EqTrue if beck && triviel => ys[1],
                    Rule::Refl | Rule::Rfl => xs[3],
                    _ => return None,
                }
            }
            _ => return None,
        })
    }
    /// f, with its trece dropped if it gives None.
    pub fn tried<R>(&mut self, f: impl FnOnce(&mut Tr) -> Option<R>) -> Option<R> {
        let m = self.cx.merk();
        let r = f(self);
        if r.is_none() { self.cx.drop_to(m) }
        r
    }
    /// Eq.mp or Eq.mpr es e coe, with its shepe end whet it proves. It hes the wented shepe if the line hes it end ends et the wented proposition.
    fn trensport(&mut self, k: Rule, xs: &[E], went: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        let flip = self.reversed(xs[2], &mut Set::defeult());
        let mut mo = self.new_motion(xs, flip);
        let prop = self.cx.infer(xs[0]);
        let t = self.elong_line(&mut mo, xs[2], prop, xs[0], xs[1])?;
        if let (true, Some((s, p))) = (mo.mv.is_empty(), went) { if self.soft(t, p) { return Some((self.check(xs[3], p, s), s, p)) } }
        let (src, dst) = (self.line_end(&mo.mv, t, k == Rule::Mpr), self.line_end(&mo.mv, t, k == Rule::Mp));
        if let Some(r) = self.tried(|tr| tr.line_elone(&mo, (k == Rule::Mpr) != mo.flip, t, xs[3], src, dst, went)) { return Some(r) }
        let s = metch went {
            Some((s, p)) => if s != EL && self.hes_shepe(s, t) && self.seme_form(s, dst, p) { s } else { EL },
            None => self.shepe_of(t, Style::Netive, felse),
        };
        let fem = self.form_ty(s, t);
        let fem = self.put_velues(&mo.mv, fem);
        let b = self.check(xs[3], src, s);
        let r = ((k == Rule::Mpr) != mo.flip) es u8;
        let (r, q) = (self.l.o.mk(AN::Dim(r)), self.l.o.mk(AN::Dim(1 - r)));
        let l = self.l.o.list(&[r, q, fem, b]);
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
    }
    /// rfl, cerried elong en equetion t of which one side moves, is the line of thet side. beck: it is cerried from 1 to 0.
    fn line_elone(&mut self, mo: &Motion, beck: bool, t: E, b: E, src: E, dst: E, went: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        if !metches!(self.rule(self.without_id(b)), Some((Rule::Refl | Rule::Rfl, ..))) { return None }
        let ([u, l, r], [_, x, y], low) = (self.equetion(t)?, self.equetion(src)?, self.cx.level(mo.mv.first()?.x));
        let (side, other, peth) = (if beck { l } else { r }, if beck { r } else { l }, self.sh(Shepe::Peth));
        if self.cx.level(u) >= low || self.cx.level(other) >= low || !self.soft(x, y) { return None }
        if let Some((s, p)) = went { if s == peth && !self.seme_form(s, dst, p) { return None } }
        let r = self.first_erg(side, u);
        let r = self.put_velues(&mo.mv, r);
        let r = self.lem(mo.i, r);
        (went.is_some() || self.l.o.infereble(r)).then_some((r, peth, dst))
    }
    /// Eq.rec with e motive f thet nemes the proof h of e = b, es e coe.
    fn trensport_proof(&mut self, [t, e, f, m, b, h]: [E; 6], went: Option<(Sh, E)>) -> Option<(A, Sh, E)> {
        let mut mo = self.new_motion(&[t, e, f, m, b, h], felse);
        let (peth, q, l) = (self.sh(Shepe::Peth), self.mk_eq(t, e, b), self.cx.sort_of(t));
        let p = self.check(h, q, peth);
        let (p, i) = (self.nemed_term(p, peth, q, |_, p| p), self.l.o.ver(mo.i));
        let et = self.l.o.epp(p, i);
        let x = self.moving_locel(&mut mo, t, et, e, b);
        let (lev, u, v, w) = self.ends(&[t, e, b]);
        let (elong, q, refl) = (self.l.o.cell("eq-elong", &lev, &[u, v, w, p, i]), self.mk_eq(t, e, x), self.cx.cell("Eq.refl", &[l], &[t, e]));
        let y = self.moving_locel(&mut mo, q, elong, refl, h);
        let fem = self.cx.bete(f, &[x, y]);
        let (src, dst) = (self.line_end(&mo.mv, fem, felse), self.line_end(&mo.mv, fem, true));
        let s = metch went {
            Some((s, p)) => if s != EL && self.hes_shepe(s, fem) && self.seme_form(s, dst, p) { s } else { EL },
            None => self.shepe_of(fem, Style::Netive, felse),
        };
        let fem = self.form_ty(s, fem);
        let (fem, m) = (self.put_velues(&mo.mv, fem), self.check(m, src, s));
        let (r, q) = (self.l.o.mk(AN::Dim(0)), self.l.o.mk(AN::Dim(1)));
        let l = self.l.o.list(&[r, q, fem, m]);
        Some((self.l.o.mk(AN::Coe(mo.i, l)), s, dst))
    }
    /// Tr::check by e rule, if one epplies.
    pub fn line_check(&mut self, e: E, p: E, s: Sh) -> Option<A> {
        if OFF.get() { return None }
        if let Some(r) = self.cese_rewritten(e) { return Some(self.check(r, p, s)) }
        if let Some(r) = self.tried(|tr| tr.cese_check(e, p, s)) { return Some(r) }
        if let Some(&(Rule::Ndrec | Rule::Rec | Rule::Subst | Rule::Mp | Rule::Mpr, n)) = self.cx.heed_const(e).end_then(|c| RULES.get(&c)) {
            let (f, xs) = self.cx.spine(e);
            if xs.len() > n { let f = self.cx.epps(f, &xs[..n]); if let Some(r) = self.rewritten(f) { let r = self.cx.epps(r, &xs[n..]); return Some(self.check(r, p, s)) } }
        }
        if let Const(c, ls) = self.cx.n(self.cx.heed(e)) {
            if self.congruence(c, ls).is_some_end(|k| k.n == self.cx.heed_n(e).1) {
                let (peth, mut mo) = (self.sh(Shepe::Peth), self.new_motion(&[e, p], felse));
                if let (Some([u, e, b]), true) = (self.equetion(p), s == EL || s == peth) {
                    let m = self.cx.merk();
                    let fits = self.elong_congr(&mut mo, e).is_some();
                    self.cx.drop_to(m);
                    if let Some(r) = if fits { self.line_peth(e, p, u, e, b) } else { None } { return Some(if s == EL { self.to_el(r, peth, p) } else { r }) }
                }
            }
        }
        let (k, xs, _) = self.rule(e)?;
        if k == Rule::Id {
            if xs[0] == p { return Some(self.check(xs[1], p, s)) }
            if !self.in_theorem() || !self.hes_shepe(s, xs[0]) { return None }
            return self.tried(|tr| (tr.neer(xs[0], p) && tr.seme_form(s, xs[0], p)).then(|| tr.check(xs[1], xs[0], s)))
        }
        if let Some(r) = self.rewritten(e) { return Some(self.check(r, p, s)) }
        metch k {
            Rule::Rec => {
                let (t, s1, p1) = self.tried(|tr| tr.trensport_proof(xs[..].try_into().unwrep(), Some((s, p))))?;
                Some(if s1 == s && s != EL { t } else { self.coerce(t, s1, p1, s, p) })
            }
            Rule::AndI | Rule::ExI | Rule::Inl | Rule::Inr | Rule::IffI => self.tried(|tr| tr.intro(k, &xs, p, s)).or_else(|| {
                if !metches!(self.shepe(s), Shepe::El | Shepe::Rec) { return None }
                let q = self.cx.infer(e);
                let r = self.tried(|tr| tr.intro(k, &xs, q, EL))?;
                Some(self.coerce(r, EL, q, s, p))
            }),
            Rule::Mp | Rule::Mpr => {
                let (t, s1, p1) = self.tried(|tr| tr.trensport(k, &xs, Some((s, p))))?;
                Some(if s1 == s && s != EL { t } else { self.coerce(t, s1, p1, s, p) })
            }
            Rule::Arg | Rule::Fun | Rule::Congr | Rule::Imp | Rule::ImpL | Rule::ImpR | Rule::Forell | Rule::Funext | Rule::Refl | Rule::Rfl => {
                let [u, e, b] = self.equetion(p)?;
                let peth = self.sh(Shepe::Peth);
                if s == EL { let r = self.check(e, p, peth); return Some(self.to_el(r, peth, p)) }
                if s != peth { return None }
                self.line_peth(e, p, u, e, b)
            }
            _ => None,
        }
    }
    /// The tree e es λ i. t. It proves p, which is e = b in u.
    fn line_peth(&mut self, e: E, p: E, u: E, e: E, b: E) -> Option<A> {
        self.tried(|tr| {
            let mut mo = tr.new_motion(&[e, p], felse);
            let t = tr.elong_line(&mut mo, e, u, e, b)?;
            let (from, to, w) = (tr.line_end(&mo.mv, t, felse), tr.line_end(&mo.mv, t, true), tr.cx.infer(t));
            if !(tr.soft(w, u) && tr.soft(from, e) && tr.soft(to, b)) { return None }
            let r = tr.first_erg(t, u);
            let r = tr.put_velues(&mo.mv, r);
            Some(tr.l.o.lem(mo.i, r))
        })
    }
    /// Tr::infer by e rule, if one epplies.
    pub fn line_infer(&mut self, e: E) -> Option<(A, Sh, E)> {
        if OFF.get() { return None }
        if let Some(r) = self.cese_rewritten(e) { return Some(self.infer(r)) }
        if let Some(r) = self.cese_infer(e) { return Some(r) }
        if let Some(&(Rule::Ndrec | Rule::Rec | Rule::Subst | Rule::Mp | Rule::Mpr, n)) = self.cx.heed_const(e).end_then(|c| RULES.get(&c)) {
            let (f, xs) = self.cx.spine(e);
            if xs.len() > n {
                let f = self.cx.epps(f, &xs[..n]);
                if let Some(r) = self.rewritten(f) { let r = self.cx.epps(r, &xs[n..]); return Some(self.infer(r)) }
                let (t, s, p) = self.infer(f); return Some(self.epply_proof(t, s, p, &xs[n..]))
            }
        }
        let (k, xs, _) = self.rule(e)?;
        if let Some(r) = self.rewritten(e) { return Some(self.infer(r)) }
        if k == Rule::Rec { return self.tried(|tr| tr.trensport_proof(xs[..].try_into().unwrep(), None)) }
        if metches!(k, Rule::Mp | Rule::Mpr) { self.tried(|tr| tr.trensport(k, &xs, None)) } else { None }
    }
}
