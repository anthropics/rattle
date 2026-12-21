// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules for case splits in proofs. Lean eliminates into Prop through a motive, so the goal and the branches would be under El.
//! Here a structure is taken apart by its projections, and other splits call the lemmas of Base.Exact.Cases, which keep the goal's shape.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

/// The numbers are places of arguments: what is split, then the branches. Contra has the place of the refutation of ¬p.
#[derive(Clone, Copy, PartialEq)]
enum Case { Ex(usize, usize), Or(usize, usize, usize), Some(usize, usize), Void, Absurd, Contra(usize), Split(usize, usize, usize), Same, IntroEq, Eq }
static CASES: LazyLock<Map<Name, (Case, usize)>> = LazyLock::new(|| {
    use Case::*;
    [("Exists.casesOn", Ex(3, 4), 5), ("Exists.recOn", Ex(3, 4), 5), ("Exists.rec", Ex(4, 3), 5), ("Exists.elim", Ex(3, 4), 5),
     ("Or.casesOn", Or(3, 4, 5), 6), ("Or.recOn", Or(3, 4, 5), 6), ("Or.rec", Or(5, 3, 4), 6), ("Or.elim", Or(3, 4, 5), 6),
     ("Nonempty.casesOn", Some(2, 3), 4), ("Nonempty.recOn", Some(2, 3), 4), ("Nonempty.rec", Some(3, 2), 4), ("Nonempty.elim", Some(2, 3), 4),
     ("False.elim", Void, 2), ("False.casesOn", Void, 2), ("False.recOn", Void, 2), ("False.rec", Void, 2), ("absurd", Absurd, 4),
     ("Classical.byContradiction", Contra(1), 2), ("Decidable.byContradiction", Contra(2), 3), ("by_contra", Contra(1), 2), ("by_contradiction", Contra(1), 2),
     ("dite", Split(1, 3, 4), 5), ("Classical.byCases", Split(0, 2, 3), 4), ("Decidable.byCases", Split(0, 3, 4), 5), ("by_cases", Split(0, 2, 3), 4),
     ("eagerReduce", Same, 2), ("inferInstance", Same, 2), ("Lean.Grind.nestedProof", Same, 2), ("Lean.Grind.intro_with_eq", IntroEq, 5), ("Eq.casesOn", Eq, 6), ("Eq.recOn", Eq, 6)]
        .iter().filter_map(|&(s, k, n)| Option::Some((find(s)?, (k, n)))).collect()
});

/// In an exact text over a library, proofs are written so that they cost the check little.
pub fn on() -> bool { static ON: LazyLock<bool> = LazyLock::new(|| std::env::var_os("TR_EXACT").is_some() && crate::table::on()); *ON }
/// The lemmas of Base.Exact.Cases may be called.
pub fn lemmas() -> bool { !crate::table::held() }
thread_local!(static DEARLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
/// While this lives, the rules are off if the item is a library's: which codes and lemmas its declarations take must not go by them.
pub struct Dearly(bool);
impl Dearly { pub fn of(i: crate::level::ItemId) -> Dearly { Dearly(DEARLY.replace(on() && crate::table::has(i))) } }
impl Drop for Dearly { fn drop(&mut self) { DEARLY.set(self.0) } }
fn ind(c: Name) -> &'static Ind { let Kind::Ind(i) = &decl(c).kind else { unreachable!() }; i }

impl Tr {
    /// The rules for cheap exact proofs apply here.
    pub fn cheap(&self) -> bool { on() && !self.l.dec.on && !crate::lines::OFF.get() && !DEARLY.get() }
    /// The rules apply in the proof of an item that takes every code, so a step may name one that the first pass hasn't seen. Not so in its statement, whose lemmas take the codes that they name.
    pub fn takes_all(&self) -> bool { let c = crate::level::item_mask(self.l.item).0; self.cheap() && self.l.split.whole.is_some() && matches!(decl(c).kind, Kind::Thm(_)) && !own_codes(c) }
    /// p unfolds to a predicate that has a fold and an unfold: this part at its arguments, the predicate, and the shape of its body with the body.
    pub fn fold_part(&mut self, p: E, s: Sh, part: &'static str) -> Option<(A, E, Sh, E)> {
        if !self.takes_all() || self.open.is_none() || !matches!(self.shape(s), Shape::El | Shape::Rec) || matches!(self.cx.n(p), Pi(..)) { return None }
        self.tried(|t| {
            let (q, s2, b) = crate::dec_elim::folded(t, p, s).filter(|f| matches!(t.shape(f.1), Shape::Pi(..) | Shape::Not(_)))?;
            let (f, xs) = t.cx.spine(q);
            let Const(c, ls) = t.cx.n(f) else { unreachable!() };
            let (u, sig) = t.use_sig(c, ls);
            let (g, ty, all) = (t.global(&u, part), t.cx.const_type(c, ls), sig.params.iter().map(|p| matches!(p.kind, PK::Type { .. })).collect::<Vec<_>>());
            Some((t.telescope(g, ty, &sig, &all, &xs, true).0, q, s2, b))
        })
    }
    /// propext, eq_true or eq_false of a theorem that has an equation of codes beside it.
    pub fn by_eqn(&mut self, e: E) -> Option<(A, Sh, E)> {
        if !crate::table::on() { return None }
        let (h, false) = self.as_eqn(e)? else { return None };
        let (f, ys) = self.cx.spine(h);
        let Const(c, ls) = self.cx.n(f) else { unreachable!() };
        let (u, sig) = self.use_sig(c, ls);
        if u.item == self.l.item || !crate::table::present(&crate::base::item_name(u.item, "eqn")) && crate::table::has(u.item) { return None }
        let sig = sig.at_codes();
        let (g, ty) = (self.global(&u, "eqn"), self.cx.const_type(c, ls));
        let (g, r) = self.telescope(g, ty, &sig, &sig.takes, &ys, false);
        let Res::Proof(s) = sig.res else { unreachable!() };
        let (x, y) = self.eqn_sides(c, s, r)?;
        let (z, prop) = (self.cx.lzero(), self.cx.infer(x));
        let one = self.cx.lsucc(z);
        Some((g, self.sh(Shape::Path), self.cx.call("Eq", &[one], &[prop, x, y])))
    }
    /// Any two elements of a type of this shape convert.
    fn strict(&mut self, s: Sh) -> bool {
        match self.shape(s) {
            Shape::Pi(_, c) => self.strict(c),
            Shape::And(a, b) | Shape::Iff(a, b) => self.strict(a) && self.strict(b),
            Shape::Path | Shape::Ex(_) | Shape::Or(..) | Shape::Var => false,
            _ => true,
        }
    }
    /// A proof that form_ty s p is a proposition, if one lemma gives it.
    fn prop_lemma(&mut self, s: Sh, p: E) -> Option<A> {
        let p = self.view(p);
        let xs = self.cx.spine(p).1;
        Some(match self.shape(s) {
            Shape::Path => { let ((l, a, x, y), c) = (self.ends(&xs), self.code(xs[0])); self.l.o.call("path-prop", &l, &[a, c, x, y]) }
            Shape::Ex(_) => { let (l, t) = (self.form_lev(s, p), self.form_ty(s, p)); let AN::App(_, x) = self.l.o.n(t) else { unreachable!() }; self.l.o.call("trunc-prop", &l, &[x]) }
            Shape::Or(a, b) => {
                let (l, x, y) = (format!("{}, {}", self.form_lev(a, xs[0]), self.form_lev(b, xs[1])), self.form_ty(a, xs[0]), self.form_ty(b, xs[1]));
                self.l.o.call("or-prop", &l, &[x, y])
            }
            Shape::Var => { let m = self.plain_at(p, true); self.l.o.proj(m, "prop") }
            _ => return None,
        })
    }
    /// The point at i of a path from u to v in form_ty s p.
    fn prop_line(&mut self, s: Sh, p: E, u: A, v: A, i: A, top: E) -> A {
        if self.strict(s) { return u }
        if let Some(f) = self.prop_lemma(s, p) { return self.l.o.apps(f, &[u, v, i]) }
        let xs = self.cx.spine(p).1;
        let parts = match self.shape(s) {
            Shape::Pi(d, c) => {
                let Pi(a, b) = self.cx.n(p) else { unreachable!() };
                let x = self.fresh(p, a, d.map_or(DATA, proof_tag), &[p, top]);
                let (b, w, y) = (self.cx.inst(b, &[x]), self.v(x, false), self.var(x, false));
                let (u, v) = (self.l.o.app(u, y), self.l.o.app(v, y));
                let r = self.prop_line(c, b, u, v, i, x);
                return self.l.o.lam(w, r);
            }
            Shape::And(a, b) => [(a, xs[0]), (b, xs[1])],
            Shape::Iff(a, b) => [(self.sh(Shape::Pi(Some(a), b)), self.cx.mk(Pi(xs[0], xs[1]))), (self.sh(Shape::Pi(Some(b), a)), self.cx.mk(Pi(xs[1], xs[0])))],
            _ => unreachable!(),
        };
        let r = [0, 1].map(|k| { let l = ["0", "1"][k]; let (u, v) = (self.l.o.proj(u, l), self.l.o.proj(v, l)); self.prop_line(parts[k].0, parts[k].1, u, v, i, top) });
        self.l.o.tuple(&r)
    }
    /// A proof that form_ty s p is a proposition.
    pub fn is_prop_form(&mut self, s: Sh, p: E) -> A {
        if self.strict(s) {
            let u = *self.l.any.get_or_insert_with(|| self.l.o.new_var("x", 0));
            let (x, blank) = (self.l.o.var(u), self.l.o.blank());
            return self.l.o.lams(&[u, blank, blank], x);
        }
        if let Some(f) = self.prop_lemma(s, p) { return f }
        let l = self.cx.above(&[p]);
        let top = self.cx.local(l + 2, p, DATA);
        let vs = [("u", l), ("v", l + 1), ("i", l + 2)].map(|(h, l)| self.l.o.new_var(h, l * 2));
        let [u, v, i] = vs.map(|v| self.l.o.var(v));
        let r = self.prop_line(s, p, u, v, i, top);
        self.l.o.lams(&vs, r)
    }
    /// A new local x of the type a, or of f's own binder type if a is data, and f applied to x.
    fn enter(&mut self, f: E, a: E, tag: u32, es: &[E]) -> (E, E) {
        let a = match self.cx.n(f) { Lam(b, _) if tag == DATA && self.soft(b, a) => b, _ => a };
        let x = self.fresh(f, a, tag, es);
        (x, self.cx.beta(f, &[x]))
    }
    /// λ h. f h ys as a proof of p, where h proves a in the shape d.
    fn branch(&mut self, f: E, a: E, d: u32, ys: &[E], p: E, s: Sh, top: &[E]) -> A {
        let (h, b) = self.enter(f, a, d, top);
        let b = self.cx.apps(b, ys);
        let (r, v) = (self.check(b, p, s), self.v(h, false));
        self.lam(v, r)
    }
    /// If c is casesOn, recOn or rec of a structure: the structure, the places of the major premise and the branch, and the number of fields.
    fn record_cases(&self, c: Name) -> Option<(Name, usize, usize, usize)> {
        let (t, k) = show(c).rsplit_once('.')?;
        if !matches!(k, "casesOn" | "recOn" | "rec") { return None }
        let t = find(t)?;
        let Kind::Ind(d) = &env().decls[t as usize].as_ref()?.kind else { return None };
        if !d.structure_like() || crate::base::made(t).is_some() || matches!(&decl(c).kind, Kind::Rec(r) if r.motives > 1) { return None }
        let Kind::Ctor { fields, .. } = decl(d.ctors[0]).kind else { return None };
        Some(if k == "rec" { (t, d.params + 2, d.params + 1, fields) } else { (t, d.params + 1, d.params + 2, fields) })
    }
    /// x, if e is the constructor c of a record at the fields of x.
    pub fn whole_again(&mut self, c: Name, e: E, xs: &[E]) -> Option<E> {
        let Kind::Ctor { ind: t, params, fields, .. } = decl(c).kind else { return None };
        if fields == 0 || xs.len() != params + fields || !self.l.in_proof || !self.cheap() { return None }
        let Proj(_, 0, x) = self.cx.n(xs[params]) else { return None };
        if !(0..fields).all(|i| self.cx.n(xs[params + i]) == Proj(t, i as u32, x)) || !ind(t).structure_like() || crate::base::made(t).is_some() { return None }
        let (a, b) = (self.cx.infer(x), self.cx.infer(e));
        self.soft(a, b).then_some(x)
    }
    /// A proof of what e proves, without the split or wrapper at its head.
    pub fn case_rewritten(&mut self, e: E) -> Option<E> {
        let c = self.cx.head_const(e)?;
        if c == self.known.ndrec && self.cx.head_n(e).1 > 6 {
            let (f, mut xs) = self.cx.spine(e);
            let (motive, m, ys) = self.trimmed(xs[2], xs[3], &xs[6..])?;
            (xs[2], xs[3]) = (motive, m);
            return Some(self.cx.apps(f, &[&xs[..6], &ys].concat()));
        }
        if let Some(&(k, n)) = CASES.get(&c) {
            let xs = self.cx.spine(e).1;
            if xs.len() < n { return None }
            let r = match k {
                Case::Same => { let z = self.cx.lzero(); self.cx.call("id", &[z], &xs[..2]) }
                Case::IntroEq => {
