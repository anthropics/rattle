// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decompiler's rules for rewriting: rw, simp, chains of equations, have and show.
use crate::env::*;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum K { Mpr, Mp, Id, Arg, Congr, Fun, Trans, Symm, Refl, Propext, OfTrue, OfFalse, EqTrue, EqFalse, EqSelf, IffSelf, NotFalse, ImpliesTrue, Implies, Forall, Funext, Ctx,
    Rec, Ndrec, RecOn, Subst, Substr, Calc, IffMp, IffMpr, IffRefl, IffSymm, IffTrans, IffOfEq, No }
static KS: LazyLock<Map<Name, (K, usize)>> = LazyLock::new(|| [("Eq.mpr", K::Mpr, 4), ("Eq.mp", K::Mp, 4), ("cast", K::Mp, 4), ("id", K::Id, 2), ("congrArg", K::Arg, 6), ("congr_arg", K::Arg, 6), ("congr", K::Congr, 8),
    ("congrFun", K::Fun, 6), ("congr_fun", K::Fun, 6), ("congrFun'", K::Fun, 6), ("Eq.trans", K::Trans, 6), ("Eq.symm", K::Symm, 4), ("Eq.refl", K::Refl, 2), ("rfl", K::Refl, 2), ("propext", K::Propext, 3),
    ("of_eq_true", K::OfTrue, 2), ("of_eq_false", K::OfFalse, 2), ("eq_true", K::EqTrue, 2), ("eq_false", K::EqFalse, 2), ("eq_false'", K::EqFalse, 2), ("eq_self", K::EqSelf, 2), ("iff_self", K::IffSelf, 1),
    ("not_false_eq_true", K::NotFalse, 0), ("implies_true", K::ImpliesTrue, 1), ("implies_congr", K::Implies, 6), ("implies_congr_left", K::Implies, 4), ("implies_congr_right", K::Implies, 4),
    ("forall_congr", K::Forall, 4), ("pi_congr", K::Forall, 4), ("funext", K::Funext, 5), ("implies_congr_ctx", K::Ctx, 6), ("ite_congr", K::Ctx, 12), ("Finset.sum_congr", K::Ctx, 9), ("Finset.prod_congr", K::Ctx, 9),
    ("exists_prop_congr", K::Ctx, 6), ("exists_prop_congr'", K::Ctx, 6), ("forall_prop_congr", K::Ctx, 6), ("forall_prop_congr'", K::Ctx, 6), ("iInf_congr_Prop", K::Ctx, 8), ("iSup_congr_Prop", K::Ctx, 8),
    ("Set.iUnion_congr_Prop", K::Ctx, 7), ("Set.iInter_congr_Prop", K::Ctx, 7), ("forall_prop_domain_congr", K::Ctx, 6), ("implies_dep_congr_ctx", K::Ctx, 6),
    ("Eq.rec", K::Rec, 6), ("Eq.ndrec", K::Ndrec, 6), ("Eq.recOn", K::RecOn, 6), ("Eq.subst", K::Subst, 6), ("Eq.substr", K::Substr, 6), ("Trans.trans", K::Calc, 12),
    ("Iff.mp", K::IffMp, 4), ("Iff.mpr", K::IffMpr, 4), ("Iff.refl", K::IffRefl, 1), ("Iff.rfl", K::IffRefl, 1), ("Iff.symm", K::IffSymm, 3), ("Iff.trans", K::IffTrans, 5), ("Iff.of_eq", K::IffOfEq, 3), ("Eq.to_iff", K::IffOfEq, 3), ("iff_of_eq", K::IffOfEq, 3)]
    .into_iter().filter_map(|(n, k, a)| find(n).map(|c| (c, (k, a))))
    .chain("Set.image_congr Set.image2_congr Multiset.map_congr Multiset.bind_congr Finset.biUnion_congr Finset.expect_congr finsum_congr_Prop finprod_congr_Prop existsUnique_congr \
        List.map_congr_left Finset.fold_congr Function.update_congr Filter.map_congr' bind_congr Option.map_congr Option.bind_congr' Finset.sup_congr Finset.inf_congr".split_whitespace()
        .filter_map(find).map(|c| (c, (K::Ctx, env().binders(decl(c).ty).len())))).collect());
fn is_aux(c: Name) -> bool { show(c).rsplit('.').next().unwrap().starts_with("_simp_") }
/// The theorems that simp's auxiliary lemmas restate.
static RESTATED: LazyLock<Set<Name>> = LazyLock::new(|| {
    let mut r = Set::default();
    for d in env().decls.iter().flatten() { if let (Kind::Thm(v), true) = (&d.kind, is_aux(d.name)) { r.extend(env().constants(*v).into_iter().filter(|&c| matches!(decl(c).kind, Kind::Thm(_)))) } }
    r
});

#[derive(Default)]
pub struct Memo { weight: Map<E, u32>, /// parts of a tree at which simp has failed: their lists are written out
    parts: Set<E>, /// the lemma is listed bare though it fits its own result
    force: bool, /// 1: steps by computing are traced; 2: those in data, 3: all are sought among the lemmas that hold by rfl
    simps: Map<A, (Vec<(A, bool)>, Option<A>)>, pub onward: Map<(E, bool, bool), (Option<A>, crate::kernel::T)>, costs: Map<E, (u32, Option<i64>)>, /** an equation's proof, goal and shape, and the text made of it in place of a list */ eqn: Option<(E, E, Sh)>, made: Option<A>, /** the goal's sides are the chain's ends as they stand */ ends: [bool; 2], alongs: Set<E>,
    near: Set<(E, E)>, broken: bool, /** congruences that no call finds */ terms: Set<E>, plain: Vec<(Name, E)>, /** the lemmas of the list, each with what it rewrites */ others: Vec<(Name, E)>, /** the set decode is in the list */ decode: bool, bridged: Set<E>, sought: u32,
    gaps: u8, delta: Vec<Name>, spans: Vec<(E, E)>, pub thin: bool, /** a long proof states every have */ pub long: bool, pub local: bool, /// steps of rw that stand alone
    single: Set<E>, /// equations that rw takes with all arguments
    full: Set<E>, /// the calls of rw: list, last argument, at
    calls: Map<A, (Vec<(A, bool)>, Option<A>, bool)>, /// both sides are simplified, so what simp closes inside joins the list
    merge: bool, /// the theorem whose equation of codes is being made
    pub own: Option<Name> }
/// The laws in the ruleset `logic` of Base.Encode.
static LOGIC: LazyLock<Set<Name>> = LazyLock::new(|| ["and_true", "true_and", "and_false", "false_and", "and_self", "or_true", "true_or", "or_false", "false_or", "or_self", "not_true_eq_false", "not_false_eq_true",
    "implies_true", "true_implies", "false_implies", "iff_true", "true_iff", "iff_false", "false_iff", "iff_self", "eq_self"].into_iter().filter_map(find).collect());
/// simp's lemmas that hold by rfl, by the head of the left side, with its arguments' number.
static RFL: LazyLock<Map<Name, Vec<(Name, usize)>>> = LazyLock::new(|| {
    let (mut m, mut cx): (Map<Name, Vec<(Name, usize)>>, Cx) = Default::default();
    for c in include_str!("../base/RFL.txt").lines().filter_map(find) {
        let ls: Vec<L> = decl(c).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let ls = cx.levels(&ls);
        let mut t = cx.const_type(c, ls);
        while let Pi(_, b) = cx.n(t) { t = b }
        let xs = cx.spine(t).1;
        if let (true, Some(h)) = (cx.is(t, "Eq") && xs.len() == 3 && matches!(decl(c).kind, Kind::Thm(_)), xs.get(1).and_then(|&x| cx.head_const(x))) { m.entry(h).or_default().push((c, cx.spine(xs[1]).1.len())) }
    }
    for v in m.values_mut() { v.reverse() }
    m
});
struct Leaf { e: E, rev: bool, bound: Vec<E>, /** as the tree has them, or NONE */ from: E, to: E }
/// One rewriting by eq: the motive's binder and body, and the two sides.
#[derive(Clone, Copy)]
struct Step { lam: E, eq: E, from: E, to: E }

impl Tr {
    /// The kind of the head at just its arguments.
    fn kd(&mut self, e: E) -> (K, Vec<E>) {
        let Some(&(k, n)) = self.cx.head_const(e).and_then(|c| KS.get(&c)) else { return (K::No, vec![]) };
        let xs = self.cx.spine(e).1;
        if xs.len() == n { (k, xs) } else { (K::No, vec![]) }
    }
    fn strip(&mut self, mut e: E) -> E {
        loop {
            e = self.cx.head_beta(e);
            match self.kd(e) { (K::Id, xs) => e = xs[1], _ => return e }
        }
    }
    fn occurs(&self, x: E, e: E) -> bool {
        let (mut todo, mut seen, l) = (vec![e], Set::default(), self.cx.level(x));
        while let Some(a) = todo.pop() {
            if a == x { return true }
            if self.cx.level(a) < l || !seen.insert(a) { continue }
            self.cx.n(a).map(|y, _| { todo.push(y); y });
        }
        false
    }
    /// About the printed size, in words.
    pub fn words(&mut self, e: E) -> u32 {
        if let Some(&w) = self.l.dec.rw.weight.get(&e) { return w }
        deep();
        let (h, xs) = self.cx.spine(e);
        let (mut w, modes) = match self.cx.n(h) {
            Const(c, _) => (if show(c) == "OfNat.ofNat" { return 1 } else { 1 + show(c).len() as u32 / 8 }, env().binders(decl(c).ty)),
            Lam(_, b) => (1 + self.words(b), vec![]),
            Pi(a, b) => (2 + self.words(a) + self.words(b), vec![]),
            Let(_, v, b) => (2 + self.words(v) + self.words(b), vec![]),
            Proj(_, _, x) => (1 + self.words(x), vec![]),
            _ => (1, vec![]),
        };
        for (i, &x) in xs.iter().enumerate() { if modes.get(i).is_none_or(|m| m.1 == Bi::Explicit) { w = w.saturating_add(self.words(x)) } }
        let w = w.min(1 << 20);
        self.l.dec.rw.weight.insert(e, w);
        w
    }
    fn lcall(&mut self, name: &str, of: Option<E>, xs: &[E]) -> E { let ls: Vec<L> = of.map(|a| self.cx.quiet(|c| c.sort_of(a))).into_iter().collect(); self.cx.call(name, &ls, xs) }
    fn prop(&mut self) -> E { let z = self.cx.lzero(); self.cx.mk(Sort(z)) }
    fn eq_of(&mut self, a: E, x: E, y: E) -> E { self.lcall("Eq", Some(a), &[a, x, y]) }
    fn prop_eq(&mut self, x: E, y: E) -> E { let p = self.prop(); self.eq_of(p, x, y) }
    fn path(&mut self) -> Sh { self.sh(Shape::Path) }
    /// The type and sides of what e proves, an equation.
    fn sides(&mut self, e: E) -> Option<[E; 3]> {
        let mut p = self.cx.quiet(|c| c.infer(e));
        p = self.cx.head_beta(p);
        if self.cx.head_const(p) != Some(self.known.eq) { p = self.cx.quiet(|c| c.whnf(p)) }
        let xs = self.cx.spine(p).1;
        (self.cx.head_const(p) == Some(self.known.eq) && xs.len() == 3).then(|| [xs[0], xs[1], xs[2]])
    }
    /// Will its translation tell its type?
    fn plain(&mut self, e: E) -> bool {
        let e = self.strip(e);
        match self.cx.n(self.cx.head(e)) {
            Local(..) | Proj(..) => true,
            Const(c, _) => match self.kd(e) {
                (K::IffMp | K::IffMpr, xs) => self.plain(xs[2]),
                (K::Mp, xs) if self.turned(xs[2]).is_some() => false,
                (K::Mpr, xs) if self.turned(xs[2]).is_some() => self.plain(xs[3]),
                (K::OfTrue, xs) => { let h = self.strip(xs[1]); let h = self.open_aux(h); matches!(self.kd(h), (K::EqTrue, ys) if self.plain(ys[1])) }
                (K::Symm | K::IffSymm | K::Mp | K::Arg, xs) => { let h = xs[if xs.len() == 6 { 5 } else { xs.len() - 1 }]; self.plain(h) }
                (K::No, _) if matches!(KS.get(&c), Some((K::Mp, _))) => { let (f, ys) = self.cx.spine(e); ys.len() > 4 && { let h = self.cx.apps(f, &ys[..4]); self.plain(h) } }
                (K::No, _) => { let s = show(c); !KS.contains_key(&c) && c != self.known.let_fun && (matches!(decl(c).kind, Kind::Thm(_) | Kind::Axiom) || decl(c).proj.is_some() || matches!(decl(c).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.indices > 0 && ind != self.known.eq)))
                    && !["Ring", "Linarith", "LinearCombination", "FieldSimp", "Abel", "Module", "Zify", "Qify"].iter().any(|x| s.strip_prefix("Mathlib.Tactic.").is_some_and(|r| r.starts_with(x))) && !s.starts_with("Mathlib.Meta") && !s.starts_with("Lean.") && !s.starts_with("Linarith") && !s.ends_with(".elim") && !s.ends_with("byContradiction") && s != "absurd" && s != "lt_of_not_ge" }
                _ => false,
            },
            _ => false,
        }
    }
    /// Has the theorem an equation of codes, and which sides?
    pub fn eqn_sides(&mut self, c: Name, s: Sh, r: E) -> Option<(E, E)> {
        if !matches!(decl(c).kind, Kind::Thm(_)) || is_aux(c) || lean_proof(c) { return None }
        let v = self.view(r);
        let xs = self.cx.spine(v).1;
        match self.shape(s) {
            Shape::Iff(..) => Some((xs[0], xs[1])),
            Shape::Path | Shape::And(..) | Shape::Pi(..) => None,
            _ if !RESTATED.contains(&c) => None,
            Shape::Not(_) => Some((xs[0], self.cx.konst(self.known.fals, &[]))),
            _ => Some((r, self.cx.konst(self.known.tru, &[]))),
        }
    }
    /// That equation's statement and its proof, as Lean terms.
    pub fn eqn_proof(&mut self, c: Name, ls: Ls, xs: &[E], s: Sh, r: E) -> Option<(E, E)> {
        let (a, b) = self.eqn_sides(c, s, r)?;
        let h = self.cx.mk(Const(c, ls));
        let h = self.cx.apps(h, xs);
        let e = match self.shape(s) { Shape::Iff(..) => self.lcall("propext", None, &[a, b, h]), Shape::Not(_) => self.lcall("eq_false", None, &[a, h]), _ => self.lcall("eq_true", None, &[a, h]) };
        Some((self.prop_eq(a, b), e))
    }
    /// e is propext, eq_true or eq_false of a theorem that has an equation of codes: its use, and whether it is turned.
    pub(crate) fn as_eqn(&mut self, e: E) -> Option<(E, bool)> {
        let (k, xs) = self.kd(e);
        if !matches!(k, K::Propext | K::EqTrue | K::EqFalse) { return None }
        let (mut h, mut rev) = (self.strip(*xs.last().unwrap()), false);
        while let ((K::IffSymm, ys), K::Propext) = (self.kd(h), k) { h = self.strip(ys[2]); rev = !rev }
        let (f, ys) = self.cx.spine(h);
        let Const(c, ls) = self.cx.n(f) else { return None };
        if self.l.dec.rw.own == Some(c) || !self.named_law(c, ls) { return None }
        let (u, sig) = self.use_sig(c, ls);
        let Res::Proof(s) = sig.res else { return None };
        if sig.params.len() != ys.len() || crate::base::is_base(u.item) && crate::base::row(u.item, "eqn").is_none() { return None }
        let ok = match self.shape(s) { Shape::Iff(..) => k == K::Propext, Shape::Not(_) => k == K::EqFalse, _ => k == K::EqTrue };
        let t = self.cx.const_type(c, ls);
        let (_, r) = self.cx.open_pis(t, 1, ys.len());
        (ok && self.eqn_sides(c, s, r).is_some()).then_some((h, rev))
    }
    /// No projection, or one that has a lemma of its own.
    fn named_law(&mut self, c: Name, ls: Ls) -> bool {
        if decl(c).proj.is_none() { return true }
        let item = crate::level::resolve(&mut self.cx, c, ls).item;
        !decl(c).instance && crate::inst::has_slot(item) && item != self.l.item
    }
    /// simp's auxiliary lemma, as what it restates.
    fn open_aux(&mut self, e: E) -> E {
        let (f, xs) = self.cx.spine(e);
        let Const(c, ls) = self.cx.n(f) else { return e };
        if let Some((to, n)) = match show(c) { "Mathlib.Tactic.Push.not_forall_eq" => Some(("Classical.not_forall", 2)), "Mathlib.Tactic.Push.not_and_eq" => Some(("not_and", 2)), _ => None } {
            if let (true, Some(d)) = (xs.len() == n, find(to)) { let (h, s) = (self.cx.mk(Const(d, ls)), self.sides(e)); let h = self.cx.apps(h, &xs); if let Some(s) = s { return self.lcall("propext", None, &[s[1], s[2], h]) } }
        }
        if let Some((d, n)) = match show(c) { "Mathlib.Tactic.Push.not_exists" => find("not_exists").map(|d| (d, 2)), "Decidable.not_not" => find("Classical.not_not").filter(|&d| crate::level::plain(d).is_empty() || self.earlier(d)).map(|d| (d, 1)), _ => None } {
            if xs.len() == 2 { let h = self.cx.mk(Const(d, ls)); return self.cx.apps(h, &xs[..n]) }
        }
        if let (n @ ("ite_eq_left_of_eq_true" | "ite_eq_right_of_eq_false"), 6) = (show(c), xs.len()) {
            let left = n.ends_with("true");
            let h = self.strip(xs[5]);
            let h = self.open_aux(h);
            let h = match self.kd(h) { (K::EqTrue | K::EqFalse, ys) if !self.cx.is(h, "eq_false'") => ys[1], _ => self.lcall(if left { "of_eq_true" } else { "of_eq_false" }, None, &[xs[1], xs[5]]) };
            let ls = self.cx.ls(ls);
            return self.cx.call(if left { "ite_eq_left" } else { "ite_eq_right" }, &ls, &[xs[1], xs[2], h, xs[0], xs[3], xs[4]]);
        }
        match (show(c), xs.len()) {
            ("Decidable.decide.congr_simp", 5) => if let Some(d) = find("Bool.decide_congr").filter(|&d| self.earlier(d)) {
                let (h, f) = (self.lcall("Iff.of_eq", None, &xs[..3]), self.cx.mk(Const(d, ls)));
                return self.cx.apps(f, &[xs[0], xs[1], xs[3], xs[4], h]);
            },
            ("ite.congr_simp", 12) => if let Some(d) = find("ite_congr").filter(|&d| self.earlier(d)) {
                let (no, f) = (self.lcall("Not", None, &xs[2..3]), self.cx.mk(Const(d, ls)));
                let (u, v) = (self.cx.mk(Lam(xs[2], xs[8])), self.cx.mk(Lam(no, xs[11])));
                return self.cx.apps(f, &[xs[0], xs[1], xs[2], xs[6], xs[9], xs[7], xs[10], xs[4], xs[5], xs[3], u, v]);
            },
            (s, n) if s.rsplit('.').next().unwrap().starts_with("_gcongr_") && n >= env().binders(decl(c).ty).len() => if let Some(v) = self.cx.const_value(c, ls) { return self.cx.beta(v, &xs) },
            _ => {}
        }
        if !is_aux(c) || xs.len() < env().binders(decl(c).ty).len() { return e }
        let Some(v) = self.cx.const_value(c, ls) else { return e };
        let v = self.cx.beta(v, &xs);
        let v = self.strip(v);
        let v = match self.kd(v) { (K::Propext, ys) => { let h = self.strip(ys[2]); let g = self.open_aux(h); if g != h { let q = self.cx.quiet(|c| c.infer(g)); let zs = self.cx.spine(q).1; self.lcall("propext", None, &[zs[0], zs[1], g]) } else { v } } _ => v };
        let mut w = v;
        while let (K::Symm, ys) = self.kd(w) { w = self.strip(ys[3]) }
        let short = matches!(self.kd(w).0, K::Propext | K::EqTrue | K::EqFalse);
        if short || self.as_eqn(w).is_some() || self.kd(w).0 == K::No && matches!(self.cx.n(self.cx.head(w)), Const(c, ls) if self.named_law(c, ls) && !KS.contains_key(&c)) { v } else { e }
    }
    /// The equations at the leaves of a tree of congruences.
    fn tips(&mut self, e: E, rev: bool, bound: &mut Vec<E>, r: &mut Vec<Leaf>) { self.tips_at(e, NONE, NONE, rev, bound, r) }
    fn tips_at(&mut self, e: E, from: E, to: E, rev: bool, bound: &mut Vec<E>, r: &mut Vec<Leaf>) {
        if self.l.dec.rw.gaps == 0 || from == NONE { return self.tips_in(e, from, to, rev, bound, r) }
        let x = self.strip(e);
        let Some([_, a, b]) = self.sides(x) else { return self.tips_in(e, from, to, rev, bound, r) };
        let u = if rev { self.gap(to, b, bound, r) } else { self.gap(from, a, bound, r) };
        self.tips_in(e, a, b, rev, bound, r);
        let v = if rev { self.gap(a, from, bound, r) } else { self.gap(b, to, bound, r) };
        if !u && self.by_k(from, a) || !v && self.by_k(b, to) { self.l.dec.rw.broken = true }
    }
    fn tips_in(&mut self, e: E, from: E, to: E, rev: bool, bound: &mut Vec<E>, r: &mut Vec<Leaf>) {
        deep();
        let e = self.strip(e);
        let mut e = self.open_aux(e);
        if matches!(self.kd(e).0, K::Rec | K::Ndrec) { if let Some(x) = self.restate(e) { if matches!(self.kd(x).0, K::Arg | K::Refl) { e = x } } }
        let (k, xs) = self.kd(e);
        match k {
            K::Refl | K::IffRefl => {}
            K::Trans if rev => { self.tips_at(xs[5], xs[2], xs[3], rev, bound, r); self.tips_at(xs[4], xs[1], xs[2], rev, bound, r) }
            K::Trans => { self.tips_at(xs[4], xs[1], xs[2], rev, bound, r); self.tips_at(xs[5], xs[2], xs[3], rev, bound, r) }
            K::Symm => self.tips_at(xs[3], xs[1], xs[2], !rev, bound, r),
            K::Arg => self.tips_at(xs[5], xs[2], xs[3], rev, bound, r),
            K::Fun => self.tips_at(xs[4], xs[2], xs[3], rev, bound, r),
            K::Congr => { self.tips_at(xs[6], xs[2], xs[3], rev, bound, r); self.tips_at(xs[7], xs[4], xs[5], rev, bound, r) }
            K::Implies if xs.len() == 6 => { self.tips_at(xs[4], xs[0], xs[1], rev, bound, r); self.tips_at(xs[5], xs[2], xs[3], rev, bound, r) }
            K::Implies => self.tips(xs[3], rev, bound, r),
            K::IffOfEq => self.tips_at(xs[2], xs[0], xs[1], rev, bound, r),
            K::No if self.congruent(e).is_some_and(|c| c.0.is_empty() && { let a = self.sides(e).unwrap()[1]; let xs = self.cx.spine(a).1; c.1.iter().all(|&i| self.cx.is_proof(xs[i])) }) => {}
            K::No if self.congruent(e).is_some_and(|c| c.1.is_empty()) => for (h, a, b, _) in self.congruent(e).unwrap().0 { self.tips_at(h, a, b, rev, bound, r) },
            K::No if self.l.dec.rw.merge && self.cx.is(e, "Lean.Data.AC.Context.eq_of_norm") && self.laws_of(e, bound, r).is_some() => {}
            K::OfTrue if self.l.dec.rw.merge && { let mut st = vec![]; self.chain(xs[1], &mut st); st.len() > 1 && self.kd(*st.last().unwrap()).0 == K::EqSelf } => {
                let mut st = vec![];
                self.chain(xs[1], &mut st);
                for &t in &st[..st.len() - 1] { self.tips(t, false, bound, r) }
            }
            K::Propext if { let h = self.strip(xs[2]); matches!(self.kd(h).0, K::Ctx | K::IffOfEq | K::IffRefl) } => {
                let (h, mark) = (self.strip(xs[2]), r.len());
                self.tips_at(h, from, to, rev, bound, r);
                if r.len() == mark + 1 && r[mark].e == h { r[mark].e = e }
            }
            K::Forall | K::Funext | K::Ctx => {
                let (mark, depth) = (r.len(), bound.len());
                let mut ok = true;
                let ite = self.cx.is(e, "ite_congr");
                if ite && { let h = self.strip(xs[9]); self.kd(h).0 != K::Refl } {
                    match find("ite_cond_congr").filter(|&c| self.earlier(c)) {
                        Some(c) if !rev => { let Const(_, ls) = self.cx.n(self.cx.head(e)) else { unreachable!() }; let f = self.cx.mk(Const(c, ls));
                            let x = self.cx.apps(f, &[xs[0], xs[1], xs[2], xs[7], xs[8], xs[3], xs[4], xs[9]]); r.push(Leaf { e: x, rev, bound: bound.clone(), from: NONE, to: NONE }) }
                        _ => ok = false,
                    }
                }
                let parts: Vec<E> = if k != K::Ctx { vec![xs[xs.len() - 1]] } else if ite { xs[10..].to_vec() } else { xs.iter().copied().filter(|&x| self.equates(x)).collect() };
                for x in parts {
                    if !ok { break }
                    let mut x = self.strip(x);
                    let mut ends = if k != K::Ctx { (xs[xs.len() - 3], xs[xs.len() - 2]) } else { (NONE, NONE) };
                    loop {
                        let t = self.cx.quiet(|c| c.infer(x));
                        let Pi(a, _) = self.cx.n(t) else { break };
                        let tag = self.first_tag(a);
                        let es: Vec<E> = [x, e].iter().chain(bound.last()).copied().collect();
                        let y = self.fresh(if let Lam(..) = self.cx.n(x) { x } else { t }, a, tag, &es);
                        bound.push(y);
                        x = self.cx.beta(x, &[y]);
                        if ends.0 != NONE { ends = (self.cx.beta(ends.0, &[y]), self.cx.beta(ends.1, &[y])) }
                    }
                    let at = r.len();
                    x = self.strip(x);
                    let q = self.cx.quiet(|c| c.infer(x));
                    if self.is_iff(q) && !matches!(self.kd(x).0, K::IffOfEq | K::IffRefl | K::Ctx) { let ys = self.cx.spine(q).1; x = self.lcall("propext", None, &[ys[0], ys[1], x]) }
                    self.tips_at(x, ends.0, ends.1, rev, bound, r);
                    ok = !bound[depth..].iter().any(|&y| self.cx.tag(y) != DATA && r[at..].iter().any(|l| self.occurs(y, l.e)));
                    bound.truncate(depth);
                }
                if !ok { r.truncate(mark); r.push(Leaf { e, rev, bound: bound.clone(), from, to }) }
            }
            _ => r.push(Leaf { e, rev, bound: bound.clone(), from, to }),
        }
    }
    /// e is Eq.symm of a tree.
    fn turned(&mut self, e: E) -> Option<E> {
        let e = self.strip(e);
        let (K::Symm, xs) = self.kd(e) else { return None };
        let t = self.strip(xs[3]);
        matches!(self.kd(t).0, K::Trans | K::Arg | K::Congr | K::Fun | K::Implies | K::Forall).then_some(t)
    }
    fn takes(&mut self, ls: &[Leaf]) -> Vec<(Name, E)> {
        ls.iter().take(60).filter_map(|l| { let mut h = l.e; while let (K::Propext | K::Symm | K::IffSymm, ys) = self.kd(h) { h = self.strip(*ys.last().unwrap()) }
            let s = self.sides(l.e)?; Some((self.cx.head_const(h)?, s[1 + l.rev as usize])) }).collect()
    }
    /// What the leaf puts holds what it takes: simp would go on.
    fn grows(&mut self, l: &Leaf) -> bool { self.sides(l.e).is_some_and(|[_, a, b]| if l.rev { self.occurs_in(b, a) } else { self.occurs_in(a, b) }) }
    /// Its sides are one text in AnTT.
    fn idle(&mut self, e: E) -> bool {
        let h = match self.kd(e) { (K::Propext, xs) => self.strip(xs[2]), (K::Symm, xs) => self.strip(xs[3]), _ => e };
        self.kd(h).0 == K::Refl || self.cx.head_const(h).is_some_and(|c| matches!(show(c), "ne_eq" | "ge_iff_le" | "gt_iff_lt" | "Ne.eq_1" | "GE.ge.eq_1" | "GT.gt.eq_1" | "Ne.eq_def"))
    }
    /// x proves an equation or an iff, under binders.
    fn equates(&mut self, x: E) -> bool {
        let mut t = self.cx.quiet(|c| c.infer(x));
        if !self.cx.is_prop(t) { return false }
        while let Pi(_, b) = self.cx.n(t) { t = b }
        self.cx.head_const(t).is_some_and(|c| c == self.known.eq || c == self.known.iff)
    }
    /// f.congr_simp: the equations with their sides and places, and the places that follow them.
    fn congruent(&mut self, e: E) -> Option<(Vec<(E, E, E, usize)>, Vec<usize>)> {
        if !show(self.cx.head_const(e)?).ends_with(".congr_simp") { return None }
        let [_, a, b] = self.sides(e)?;
        let ((f, xs), (g, ys)) = (self.cx.spine(a), self.cx.spine(b));
        if f != g || xs.len() != ys.len() { return None }
        let (c, args) = self.cx.spine(e);
        let (mut t, mut hs) = (self.cx.quiet(|k| k.infer(c)), vec![]);
        for (i, &h) in args.iter().enumerate() {
            let Pi(d, r) = self.cx.n(t) else { return None };
            let d = self.cx.inst(d, &args[..i]);
            let z = self.cx.spine(d).1;
            if self.cx.head_const(d) == Some(self.known.eq) && z.len() == 3 { hs.push((h, [z[0], z[1], z[2]])) }
            t = r;
        }
        let (mut moved, mut follow) = (vec![], vec![]);
        for i in 0..xs.len() { if xs[i] != ys[i] { match hs.iter().find(|h| h.1[1] == xs[i] && h.1[2] == ys[i]) { Some(h) => moved.push((h.0, xs[i], ys[i], i)), None => follow.push(i) } } }
        let same: Vec<usize> = follow.iter().copied().filter(|&i| self.cx.is_proof(xs[i]) && { let (t, u) = (self.cx.quiet(|c| c.infer(xs[i])), self.cx.quiet(|c| c.infer(ys[i]))); t == u }).collect();
        follow.retain(|i| !same.contains(i));
        Some((moved, follow))
    }
    /// S.mk.congr_simp at the goal x = y, by S.ext.
    fn by_ext(&mut self, e: E, x: E, y: E) -> Option<E> {
        let (moved, follow) = self.congruent(e)?;
        let a = self.sides(e)?[1];
        let (f, xs) = self.cx.spine(a);
        let Const(k, ls) = self.cx.n(f) else { return None };
        let Kind::Ctor { ind, params, fields, .. } = decl(k).kind else { return None };
        let ext = find(&format!("{}.ext", show(ind))).filter(|&c| self.earlier(c) && matches!(decl(c).kind, Kind::Thm(_)))?;
        if xs.len() != params + fields || !follow.iter().all(|&i| self.cx.is_proof(xs[i])) || moved.iter().any(|m| m.3 < params) { return None }
        let own: Vec<L> = decl(ext).levels.iter().map(|&u| self.cx.lmk(LN::Param(u))).collect();
        let own = self.cx.levels(&own);
        let t = self.cx.const_type(ext, own);
        let bs = self.cx.open_pis(t, 1, usize::MAX).0;
        let at = bs.iter().position(|&b| self.cx.head_const(self.cx.local_type(b)) == Some(ind))?;
        let (g, ps) = self.cx.spine(self.cx.local_type(bs[at]));
        let Const(_, l2) = self.cx.n(g) else { unreachable!() };
        let (l2, l1) = (self.cx.ls(l2), self.cx.ls(ls));
        let lv: Vec<L> = decl(ext).levels.iter().map(|&u| l2.iter().position(|&l| self.cx.ln(l) == LN::Param(u)).map(|i| l1[i])).collect::<Option<_>>()?;
        let mut args: Vec<E> = bs[..at].iter().map(|b| ps.iter().position(|p| p == b).map(|i| xs[i])).collect::<Option<_>>()?;
        args.extend([x, y]);
        for &b in bs.get(at + 2..)? {
            let q = self.cx.local_type(b);
            let zs = self.cx.spine(q).1;
            if self.cx.head_const(q) != Some(self.known.eq) || zs.len() != 3 { return None }
            let p = decl(self.cx.head_const(zs[1])?).proj?;
            if p.ctor != k || self.cx.spine(zs[1]).1.len() != p.params + 1 { return None }
            let i = params + p.index;
            args.push(match moved.iter().find(|m| m.3 == i) { Some(m) => m.0, None => { let t = self.cx.quiet(|c| c.infer(xs[i])); self.lcall("Eq.refl", Some(t), &[t, xs[i]]) } });
        }
        let h = self.cx.konst(ext, &lv);
        Some(self.cx.apps(h, &args))
    }
    /// The tree moves the left side alone, by a congruence of a constructor.
    fn left_by_ext(&mut self, e: E, steps: &[E], p: E, s: Sh) -> Option<A> {
        let &[t] = steps else { return None };
        let k = self.site(e, "left")?;
        let (f, ts) = self.root(t)?;
        let (true, &[None, Some(t), None]) = (self.cx.head_const(f) == Some(self.known.eq), &ts[..]) else { return None };
        if t == NONE { return None }
        let (t, ys) = (self.strip(t), self.cx.spine(p).1);
        if let Some(r) = self.by_ext(t, ys[1], ys[2]) { let r = self.check(r, p, s); return Some(self.mark(k, r)) }
        let [_, x, y] = self.sides(t)?;
        let [x, y] = [x, y].map(|x| if self.cx.is(x, "Quiver.Hom.wrap") { *self.cx.spine(x).1.last().unwrap() } else { x });
        let a = self.cx.quiet(|c| c.infer(x));
        let c = self.cx.head_const(x).filter(|&c| matches!(decl(c).kind, Kind::Ctor { .. }) && self.cx.head_const(y) == Some(c))?;
        let (q, path) = (self.eq_of(a, x, y), self.path());
        if decl(c).proj.is_some() || !self.soft(q, p) { return None }
        let r = crate::dec_elim::first(self, t, q, path)?;
        let r = if s == EL { self.to_el(r, path, p) } else { r };
        Some(self.mark(k, r))
    }
    /// f.congr_simp with one equation, which proofs follow or not.
    fn ap_proof(&mut self, e: E) -> Option<(A, Sh, E)> {
        let (moved, follow) = self.congruent(e)?;
        let [ty, a, b] = self.sides(e)?;
        let (p, path) = (self.eq_of(ty, a, b), self.path());
        let (f, xs) = self.cx.spine(a);
        if moved.is_empty() && follow.is_empty() { let r = self.lcall("Eq.refl", Some(ty), &[ty, a]); return Some((self.infer(r).0, path, p)) }
        let ([(h, from, to, at)], true) = (&moved[..], follow.len() <= 2) else { return None };
        let dom = self.sides(*h)?[0];
        let x = self.fresh(NONE, dom, DATA, &[e]);
        let kinds: Vec<PK> = match self.cx.n(f) { Const(c, ls) => self.use_sig(c, ls).1.params.iter().map(|p| p.kind).collect(), _ => vec![] };
        let (mut t, mut ys, mut hs) = (self.cx.quiet(|c| c.infer(f)), vec![], vec![]);
        for (i, &y) in xs.iter().enumerate() {
            let Pi(d, r) = self.cx.n(t) else { return None };
            let d = self.cx.inst(d, &ys);
            ys.push(if i == *at { x } else if follow.contains(&i) { if !self.cx.is_prop(d) || hs.iter().any(|&k| self.occurs(k, d)) { return None } let s = match kinds.get(i) { Some(&PK::Proof(s)) => s, _ => EL }; let k = self.fresh(NONE, d, proof_tag(s), &[e, *hs.last().unwrap_or(&x)]); hs.push(k); k } else { y });
            t = r;
        }
        let body = self.cx.apps(f, &ys);
        if follow.is_empty() {
            let (g, ls) = (self.cx.bind(Lam, &[x], body), [dom, ty].map(|t| self.cx.quiet(|c| c.sort_of(t))));
            let r = self.cx.call("congrArg", &ls, &[dom, ty, *from, *to, g, *h]);
            return Some(self.infer(r));
        }
        let q = self.eq_of(dom, *from, *to);
        let (eq, (l, ta, u, v), g) = (self.check(*h, q, path), self.ends(&[dom, *from, *to]), self.val(body));
        let vs: Vec<V> = [x].iter().chain(&hs).map(|&y| self.v(y, false)).collect();
        let (mut l, tb, mut g) = (format!("{l}, {}", self.alev(ty)), self.ty(ty), self.l.o.lams(&vs, g));
        while let AN::Lam(..) = self.l.o.n(g) {
            let mut b = g;
            for _ in &vs { if let AN::Lam(_, y) = self.l.o.n(b) { b = y } }
            let mut k = b;
            for &w in vs.iter().rev() { match self.l.o.n(k) { AN::App(y, z) if self.l.o.n(z) == AN::Var(w) => k = y, _ => { k = NONE; break } } }
            if k != NONE && self.l.o.variables(&[k]).is_disjoint(&vs.iter().copied().collect()) { g = k }
            break
        }
        let mut r = vec![("{A", ta), ("{B", tb)];
        for (&k, n) in hs.iter().zip(["{P", "{Q"]) { let (d, s) = (self.cx.local_type(k), self.cx.tag(k) - 2); l = format!("{l}, {}", self.form_lev(s, d)); let c = self.form_ty(s, d); r.push((n, self.l.o.lam(vs[0], c))) }
        r.extend([("", g), ("{a", u), ("{b", v), ("", eq)]);
        for (&k, &i) in hs.iter().zip(&follow) { let d = self.cx.local_type(k); let d = self.cx.subst(d, &[x], &[*from]); let s = self.cx.tag(k) - 2; r.push(("", self.check(xs[i], d, s))) }
        Some((self.at(if hs.len() == 1 { "ap_proof" } else { "ap_proof₂" }, &l, &r), path, p))
    }
    /// A class of one law: the law.
    fn law(&mut self, mut i: E) -> Option<E> {
        for _ in 0..6 {
            let (f, xs) = self.cx.spine(i);
            let Const(c, ls) = self.cx.n(f) else { return None };
            if matches!(show(c), "Std.Associative.mk" | "Std.Commutative.mk" | "Std.IdempotentOp.mk") { return xs.last().copied() }
            i = if let Some(p) = decl(c).proj {
                let (g, ys) = self.cx.spine(xs[p.params]);
                let Const(d, ls) = self.cx.n(g) else { return None };
                let v = self.cx.const_value(d, ls)?;
                let v = self.cx.beta(v, &ys);
                *self.cx.spine(v).1.get(p.params + p.index)?
            } else { let v = self.cx.const_value(c, ls)?; self.cx.beta(v, &xs) };
        }
        None
    }
    /// c is declared before the theorem at hand.
    pub fn earlier(&self, c: Name) -> bool {
        let own = crate::level::item_const(self.l.item).0;
        let (m, n) = (decl(c).module, decl(own).module);
        let line = |c: Name| { let mut s = show(c); if let Some(k) = s.find(".0.").filter(|_| s.starts_with("_private.")) { if decl(c).range.is_none() { s = &s[k + 3..] } }
            loop { if let Some(r) = find(s).filter(|&d| decl(d).module == m).and_then(|d| decl(d).range) { return Some(r.0) } s = s.rsplit_once('.')?.0 } };
        m < n || m == n && match (line(c), line(own)) { (Some(a), Some(b)) => a < b, _ => { let ds = &env().modules[m as usize].decls; ds.iter().position(|&x| x == c) < ds.iter().position(|&x| x == own) } }
    }
    /// ac_rfl's step, as the laws by which simp sorts.
    fn laws_of(&mut self, e: E, bound: &[E], r: &mut Vec<Leaf>) -> Option<()> {
        let ctx = *self.cx.spine(e).1.get(1)?;
        let xs = self.cx.spine(ctx).1;
        fn vars(c: &Cx, e: E, r: &mut Vec<E>) { let xs = c.spine(e).1; if xs.len() == 2 { vars(c, xs[0], r); vars(c, xs[1], r) } else { r.push(e) } }
        let [mut u, mut v] = [vec![], vec![]];
        let es = self.cx.spine(e).1;
        vars(&self.cx, *es.get(2)?, &mut u); vars(&self.cx, *es.get(3)?, &mut v);
        u.sort(); v.sort();
        let twice = u != v;
        u.dedup(); v.dedup();
        if xs.len() != 7 || u != v { return None }
        let l = self.cx.above(&[e]).max(bound.last().map_or(0, |&y| self.cx.level(y) + 1));
        let vs: Vec<E> = (0..3).map(|k| self.cx.local(l + k, xs[0], DATA)).collect();
        let assoc = self.law(xs[2])?;
        let mut laws = vec![self.cx.beta(assoc, &vs)];
        if self.cx.is(xs[3], "Option.some") {
            let i = *self.cx.spine(xs[3]).1.last()?;
            let comm = self.law(*self.cx.spine(i).1.last()?)?;
            let comm = self.cx.beta(comm, &vs[..2]);
            let (f, ys) = self.cx.spine(comm);
            let Const(c, ls) = self.cx.n(f) else { return None };
            let left = find(&format!("{}_left_comm", show(c).strip_suffix("_comm")?)).filter(|&d| self.earlier(d) && decl(d).levels.len() == decl(c).levels.len())?;
            let (mut t, mut zs) = (self.cx.const_type(left, ls), vec![]);
            let n = env().binders(decl(left).ty).len().checked_sub(3)?;
            let mut pool = ys.clone();
            for k in 0..8 { if let Some(&y) = pool.get(k) { if let App(..) = self.cx.n(y) { pool.extend(self.cx.spine(y).1) } } }
            for _ in 0..n {
                let Pi(d, b) = self.cx.n(t) else { return None };
                let d = self.cx.inst(d, &zs);
                zs.push(pool.iter().copied().find(|&y| !vs.contains(&y) && self.cx.quiet(|c| { let u = c.infer(y); c.defeq(u, d) }))?);
                t = b;
            }
            let g = self.cx.mk(Const(left, ls));
            laws.push(comm);
            laws.push(self.cx.apps(g, &[&zs[..], &vs].concat()));
        }
        if twice {
            let i = *self.cx.spine(xs[4]).1.last()?;
            let idem = self.law(*self.cx.spine(i).1.last()?)?;
            let idem = self.cx.beta(idem, &vs[..1]);
            let (f, ys) = self.cx.spine(idem);
            let Const(c, ls) = self.cx.n(f) else { return None };
            let left = find(&format!("{}_left_idem", show(c).strip_suffix("_idem")?)).filter(|&d| self.earlier(d) && env().binders(decl(d).ty).len() == ys.len() + 1)?;
            let g = self.cx.mk(Const(left, ls));
            laws.extend([idem, self.cx.apps(g, &[&ys[..], &vs[1..2]].concat())]);
        }
        if !laws.iter().all(|&x| self.kd(x).0 == K::No && self.plain(x)) { return None }
        let bound = [bound, &vs].concat();
        r.extend(laws.into_iter().map(|e| Leaf { e, rev: false, bound: bound.clone(), from: NONE, to: NONE }));
        Some(())
    }
    /// An instance whose fields do not compute.
    fn neutral(&mut self, e: E) -> bool { let w = self.cx.quiet(|c| c.whnf(e)); matches!(self.cx.n(self.cx.head(w)), Local(..) | Proj(..)) }
    /// x is an argument of a definition that does not unfold by itself.
    fn shown(&mut self, x: E, e: E) -> bool {
        let (mut todo, mut seen) = (vec![e], Set::default());
        while let Some(a) = todo.pop() {
            if self.cx.level(a) < self.cx.level(x) || !seen.insert(a) { continue }
            if let App(..) = self.cx.n(a) {
                let (f, ys) = self.cx.spine(a);
                if let Const(c, ls) = self.cx.n(f) { if ys.contains(&x) && !crate::decl::open_by_mark(c) { let u = crate::level::resolve(&mut self.cx, c, ls); if !self.open.is_some_and(|o| o.contains(&u.item)) { return true } } }
                todo.extend(ys); todo.push(f)
            } else if let Lam(p, q) | Pi(p, q) = self.cx.n(a) { todo.push(p); todo.push(q) } else if let Proj(_, _, p) = self.cx.n(a) { todo.push(p) }
        }
        false
    }
    /// The lemma h with what the match finds left out. goal: for rw, where the first fit must be the one that is meant.
    /// known: for an argument of iff_mp and its kin, the sides that unification has (1 the left, 2 the right); else 0.
    fn pattern(&mut self, h: E, eqn: bool, iff: bool, rev: bool, bound: &[E], goal: Option<E>, known: u8) -> Option<A> {
        let (fact, known) = (known == 4, known & 3);
        let (f, args) = self.cx.spine(h);
        let free = |t: &Tr, a: E| !bound.iter().any(|&y| t.occurs(y, a));
        let blank = self.l.o.global("_", "");
        if let Local(_, p, _) = self.cx.n(f) {
            let tag = self.cx.tag(f);
            if eqn || tag < 2 || bound.contains(&f) { return None }
            let (mut s, mut p, mut xs) = (tag - 2, p, vec![]);
            for &a in &args {
                let (Shape::Pi(d, c), Pi(dom, b)) = (self.shape(s), self.cx.n(p)) else { return None };
                xs.push(match d { Some(d) => { if !free(self, a) || !self.plain(a) { return None } self.check(a, dom, d) } None => if goal.is_some() { self.data_arg(a, dom) } else { blank } });
                (s, p) = (c, self.cx.inst(b, &[a]));
            }
            if !iff && !fact && self.shape(s) != Shape::Path { return None }
            if goal.is_none() && !fact && !args.is_empty() {
                let (t, l) = (self.cx.local_type(f), self.cx.above(&[h]));
                let (ys, r) = self.cx.open_pis(t, l, args.len());
                let zs = self.cx.spine(r).1;
                if zs.len() >= 2 && self.fits_in(zs[zs.len() - 2 + rev as usize], &ys, zs[zs.len() - 1 - rev as usize]) > 0 { return None }
            }
            while xs.last() == Some(&blank) { xs.pop(); }
            let v = self.var(f, false);
            return Some(self.l.o.apps(v, &xs));
        }
        let Const(c, ls) = self.cx.n(f) else { return None };
        if !self.named_law(c, ls) || show(c).ends_with(".congr_simp") && self.congruent(h).is_some_and(|c| c.0.len() == 1 && c.1.len() <= 2 && { let xs = self.sides(h).unwrap()[1]; let xs = self.cx.spine(xs).1; c.1.iter().all(|&i| self.cx.is_proof(xs[i])) }) { return None }
        let (u, sig) = self.use_sig(c, ls);
        let sig = if eqn { std::sync::Arc::new(sig.at_codes()) } else { sig };
        let Res::Proof(s) = sig.res else { return None };
        let n = args.len();
        if n != sig.params.len() || !eqn && !iff && !fact && self.shape(s) != Shape::Path { return None }
        if iff && !matches!(self.shape(s), Shape::Iff(..)) || !eqn && crate::dec_elim::rule(c).is_some_and(|r| r != crate::dec_elim::R::Plain || !iff) { return None }
        let ty = self.cx.const_type(c, ls);
        let base = self.cx.above(&[h]);
        let (xs, r) = self.cx.open_pis(ty, base, n);
        if !eqn && !fact && self.cx.spine(r).1.len() < 2 { return None }
        let lhs = if fact { r } else if eqn { let (a, b) = self.eqn_sides(c, s, r)?; if rev { b } else { a } } else { let ys = self.cx.spine(r).1; ys[ys.len() - 2 + rev as usize] };
        let rhs = if fact { self.cx.konst(self.known.tru, &[]) } else if eqn { let (a, b) = self.eqn_sides(c, s, r)?; if rev { a } else { b } } else { let ys = self.cx.spine(r).1; ys[ys.len() - 1 - rev as usize] };
        let lhs = if known == 3 { r } else { lhs };
        if matches!(self.cx.n(self.cx.head(lhs)), Local(..)) { return None }
        if known == 0 && (self.adds_numeral(lhs, &xs, &args) || goal.is_none() && (show(c).ends_with("imp_iff_not_or"))) { return None }
        // antt takes the first of the list that fits
        if goal.is_none() && known == 0 && n > 0 && !self.l.dec.rw.force {
            let others = self.l.dec.rw.others.clone();
            let first = |d: Name| others.iter().position(|o| o.0 == d);
            for &(d, x) in &others { if first(d) > first(c) && self.matches(lhs, x, &xs, &mut Map::default()) { return None } }
        }
        let mut fixed = false;
        if goal.is_none() && known == 0 && n > 0 && self.fits_in(lhs, &xs, rhs) > 0 && !(self.l.dec.rw.force && self.matches(lhs, rhs, &xs, &mut Map::default())) {
            let open: Vec<E> = (0..n).filter(|&i| !matches!(sig.params[i].kind, PK::Type { .. })).map(|i| xs[i]).collect();
            if open.is_empty() || open.len() == n || self.fits_in(lhs, &open, rhs) > 0 { return None }
            fixed = true;
        }
        let seen: Vec<bool> = xs.iter().map(|&x| if known > 0 { self.unifies(x, lhs) } else { self.occurs(x, lhs) }).collect();
        let mut told = seen.clone();
        let (mut typed, mut must, mut sought, mut found, mut same) = (fixed, vec![false; n], None, vec![false; n], vec![false; n]);
        for (i, p) in sig.params.iter().enumerate() {
            let a = self.cx.local_type(xs[i]);
            if p.mode == Mode::Inst { if known == 0 && seen[i] && !self.shown(xs[i], lhs) && !self.neutral(args[i]) { typed = true; sought = Some(i) } continue }
            if let PK::Proof(s) = p.kind {
                if known == 0 && seen[i] && self.stored(xs[i], s, lhs) { found[i] = true; continue }
                if self.shape(s) == Shape::Path && { let ys = self.cx.spine(a).1; ys[1] == ys[2] } { same[i] = true; continue }
                let h = self.strip(args[i]);
                let refl = self.kd(h).0 == K::Refl && { let ys = self.cx.spine(a).1; ys.len() == 3 && xs.contains(&ys[1]) && xs.contains(&ys[2]) };
                if !refl && !free(self, h) { return None }
                let tells = refl || self.plain(h);
                for j in 0..i { if self.occurs(xs[j], a) { if tells { told[j] = true } else { must[j] = true } } }
            }
        }
        for i in (0..n).rev() { if told[i] { let a = self.cx.local_type(xs[i]); for j in 0..i { if self.occurs(xs[j], a) { told[j] = true } } } }
        // simp would go on for ever inside the opposite category, where this fits too: one morphism is written
        if known == 0 && goal.is_none() && (self.cx.is(lhs, "Quiver.Hom.op") || self.cx.is(lhs, "Quiver.Hom.unop")) {
            let homs: Vec<usize> = (0..n).filter(|&i| seen[i] && self.cx.is(self.cx.local_type(xs[i]), "Quiver.Hom")).collect();
            match homs.into_iter().min_by_key(|&i| self.words(args[i])) { Some(i) => must[i] = true, None => return None }
        }
        for i in 0..n { if must[i] { told[i] = false } }
        if let Some(g) = goal {
            if !self.first_fit(lhs, &xs, &args, g) { return None }
            if typed {
                let full: u32 = (0..n).filter(|&i| sig.params[i].mode == Mode::Explicit && sig.params[i].kind == PK::Data).map(|i| self.words(args[i])).sum();
                if full > 0 && full <= 4 { return None }
            }
        }
        let last_inst = sought.or_else(|| sig.params.iter().rposition(|p| p.mode == Mode::Inst || matches!(p.kind, PK::Type { .. })));
        if typed && goal.is_none() && !(last_inst? + 1..n).any(|i| sig.params[i].mode != Mode::Inst) && (0..n).any(|i| told[i] && sig.params[i].mode != Mode::Inst && sig.params[i].kind == PK::Data) { return None }
        let (mut out, mut own): (Vec<(Mode, String, A)>, Vec<String>) = Default::default();
        let (mut t, mut after) = (ty, false);
        for (i, p) in sig.params.iter().enumerate() {
            let Pi(d, b) = self.cx.n(t) else { unreachable!() };
            let (dom, a) = (self.cx.inst(d, &args[..i]), args[i]);
            t = b;
            let ok = free(self, a);
            let behind = typed && !after && p.mode != Mode::Inst && last_inst.is_some_and(|k| i > k);
            let x = match p.kind {
                PK::Type { arity, .. } if p.plain => {
                    if !told[i] && !ok { return None }
                    let (f, m, l) = crate::dec_poly::family(self, a, dom, arity)?;
                    own.push(l);
                    if !told[i] { out.push((p.mode, p.name.clone(), f)) } else if p.mode == Mode::Explicit { out.push((p.mode, String::new(), blank)) } else if ok { out.push((p.mode, p.name.clone(), self.l.o.raw("i$", &[f]))) }
                    if sig.takes[i] { out.push((p.code_mode, p.code.clone(), if ok { m } else { self.l.o.raw("i$", &[m]) })) }
                    continue
                }
                PK::Type { arity, .. } => {
                    let write = typed || !told[i] || known > 0 && !iff && ok && p.mode == Mode::Explicit && self.words(a) < 3;
                    if write && !ok { return None }
                    if write { out.push((p.mode, p.name.clone(), self.family_arg(a, dom, arity, Want::Ty))) } else if p.mode == Mode::Explicit { out.push((p.mode, String::new(), blank)) }
                    else if ok && (known == 0 || !iff) { let x = self.family_arg(a, dom, arity, Want::Ty); out.push((p.mode, p.name.clone(), self.l.o.raw("i$", &[x]))) }
                    if sig.takes[i] && ok { let k = self.family_arg(a, dom, arity, Want::Code); out.push((p.code_mode, p.code.clone(), k)) }
                    continue
                }
                _ if p.mode == Mode::Inst => {
                    if !ok && (typed || known > 0) { return None }
                    if !ok && seen[i] { continue }
                    let x = if let PK::Proof(s) = p.kind { self.check(a, dom, s) } else { self.data_arg(a, dom) };
                    if !ok { self.l.o.raw("i$", &[x]) } else if seen[i] && !typed && known == 0 { self.l.o.raw("i $", &[x]) } else { x }
                }
                PK::Proof(_) if same[i] => self.l.o.global("refl", ""),
                PK::Proof(s) if !found[i] => { let h = self.strip(a); if self.kd(h).0 == K::Refl && self.shape(s) == Shape::Path { self.check(a, dom, s); self.l.o.global("refl", "") } else { self.check(a, dom, s) } }
                _ if told[i] && known > 0 && !iff && ok && p.mode == Mode::Explicit && p.kind == PK::Data && self.words(a) < 2 => self.data_arg(a, dom),
                _ if told[i] => { if p.mode != Mode::Explicit && !behind { continue } blank }
                _ => { if !ok { return None } let x = self.data_arg(a, dom); if must[i] && p.mode == Mode::Implicit && !(i..n).any(|k| sig.params[k].mode == Mode::Explicit && sig.params[k].kind == PK::Data && !told[k] && self.occurs(xs[i], self.cx.local_type(xs[k]))) { self.l.o.raw("ikeep$", &[x]) } else { x } }
            };
            out.push((p.mode, p.name.clone(), x));
            if behind { after = true; if x == blank { out.push((Mode::Inst, String::new(), NONE)) } }
        }
        while known == 0 && out.last().is_some_and(|o| o.2 == blank) { out.pop(); }
        if known == 0 && !typed { let idle = self.l.o.raw("i$", &[blank]); for o in out.iter_mut().rev() { if o.2 == blank { o.2 = idle } else if o.0 != Mode::Inst { break } } }
        let mut u = u;
        if !own.is_empty() { let mut ls: Vec<&str> = u.alevels.split(", ").collect(); ls.truncate(ls.len() - own.len()); ls.extend(own.iter().map(|l| &l[..])); u.alevels = ls.join(", ") }
        let mut g = self.global(&u, if eqn { "eqn" } else { "main" });
        for (m, l, x) in out { if x != NONE { g = self.l.o.named(g, m, &l, x) } }
        if !crate::dec_elim::codes_ok(self, g) { return None }
        if typed && !after && goal.is_none() { let f = self.l.o.global("the", ""); g = self.l.o.raw("i$g $;", &[f, g]) }
        Some(g)
    }
    fn matches(&mut self, p: E, e: E, xs: &[E], to: &mut Map<E, E>) -> bool {
        if p == e { return true }
        if xs.contains(&p) { return *to.entry(p).or_insert(e) == e }
        if self.cx.level(p) < self.cx.level(xs[0]) { return false }
        let ((f, ys), (g, zs)) = (self.cx.spine(p), self.cx.spine(e));
        if xs.contains(&f) { return true }
        match (self.cx.n(f), self.cx.n(g)) {
            (Const(c, _), Const(d, _)) => {
                if c != d || ys.len() != zs.len() { return false }
                let bs = env().binders(decl(c).ty);
                (0..ys.len()).all(|i| bs.get(i).is_some_and(|b| b.1 == Bi::Inst) || self.matches(ys[i], zs[i], xs, to))
            }
            (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) if ys.is_empty() && zs.is_empty() => self.matches(a, c, xs, to) && self.matches(b, d, xs, to),
            (Lam(..), _) => ys.is_empty(),
            _ => false,
        }
    }
    /// x stands in e where unification finds it: not as a function's head, and under no local function.
    fn unifies(&mut self, x: E, e: E) -> bool {
        if e == x { return true }
        if self.cx.level(e) < self.cx.level(x) { return false }
        let (f, ys) = self.cx.spine(e);
        match self.cx.n(f) {
            Const(c, ls) => { let d = decl(c);
                let open = matches!(d.kind, Kind::Def(..)) && d.proj.is_none() && (matches!(d.red, Red::Reducible) || { let u = crate::level::resolve(&mut self.cx, c, ls); !d.instance && self.open.is_some_and(|o| o.contains(&u.item)) });
                !(open && !matches!(show(c), "GE.ge" | "GT.gt" | "Ne")) && ys.iter().any(|&y| self.unifies(x, y)) }
            Lam(a, b) | Pi(a, b) if ys.is_empty() => self.unifies(x, a) || self.unifies(x, b),
            Local(..) => f == x && ys.iter().all(|&y| matches!(self.cx.n(y), Var(_))),
            _ => false,
        }
    }
    /// The side has a + b in ℕ, and b is a numeral here: antt may see suc.
    fn adds_numeral(&mut self, lhs: E, xs: &[E], args: &[E]) -> bool {
        let (mut todo, mut seen) = (vec![lhs], Set::default());
        while let Some(a) = todo.pop() {
            if xs.is_empty() || self.cx.level(a) < self.cx.level(xs[0]) || !seen.insert(a) { continue }
            let (f, ys) = self.cx.spine(a);
            if self.cx.is(f, "HAdd.hAdd") && ys.len() == 6 { if let Some(i) = xs.iter().position(|&x| x == ys[5]) {
                let t = xs.iter().position(|&x| x == ys[0]).map_or(ys[0], |j| args[j]);
                if self.cx.is(t, "Nat") && (self.cx.is(args[i], "OfNat.ofNat") || matches!(self.cx.n(args[i]), Nat(_))) { return true }
            } }
            todo.extend(ys);
            if let Lam(p, q) | Pi(p, q) = self.cx.n(f) { todo.push(p); todo.push(q) }
        }
        false
    }
    /// The proof x is an argument in e as it stands, and not of another proof.
    fn stored(&mut self, x: E, s: Sh, e: E) -> bool {
        if self.cx.level(e) < self.cx.level(x) { return false }
        let (f, ys) = self.cx.spine(e);
        if let (Lam(_, b), true) = (self.cx.n(f), ys.is_empty()) { return self.stored(x, s, b) }
        let Const(c, ls) = self.cx.n(f) else { return false };
        let ks: Vec<PK> = self.use_sig(c, ls).1.params.iter().map(|p| p.kind).collect();
        if let Some(i) = ys.iter().position(|&y| y == x) { return ks.get(i).map_or(s == EL, |&k| k == PK::Proof(s) || k == PK::Data && s == EL) }
        (0..ys.len()).any(|i| !matches!(ks.get(i), Some(PK::Proof(_))) && self.stored(x, s, ys[i]))
    }
    /// The motive's text does not show its variable.
    fn unseen(&mut self, st: Step) -> bool { let (x, m) = self.motive(st.lam); let (c, v) = (self.val(m), self.v(x, false)); !self.l.o.variables(&[c]).contains(&v) }
    /// No other part of the goal fits the side lhs.
    fn first_fit(&mut self, lhs: E, xs: &[E], _args: &[E], goal: E) -> bool { xs.is_empty() || self.fits_in(lhs, xs, goal) == 1 }
    /// How many parts of the goal fit, up to 2.
    fn fits_in(&mut self, lhs: E, xs: &[E], goal: E) -> u32 {
        let (mut todo, mut seen, mut fits) = (vec![goal], Set::default(), 0);
        let head = self.cx.head_const(lhs);
        while let Some(a) = todo.pop() {
            if !seen.insert(a) { continue }
            if seen.len() > 20_000 { return 2 }
            if self.cx.head_const(a) == head && self.matches(lhs, a, xs, &mut Map::default()) { fits += 1; if fits > 1 { return 2 } }
            match self.cx.n(a) { App(..) => { let (f, ys) = self.cx.spine(a); todo.extend(ys); todo.push(f) } Local(..) => {} n => { n.map(|y, _| { todo.push(y); y }); } }
        }
        fits
    }
    /// e, an equation, as an inferred term under the bound variables that it names.
    fn whole(&mut self, e: E, bound: &[E]) -> Option<A> {
        let [a, x, y] = self.sides(e)?;
        let (p, path) = (self.eq_of(a, x, y), self.path());
        let mut r = if self.kd(e).0 == K::No && self.plain(e) { let (t, s, q) = self.infer(e); let t = self.kept(e, t); self.coerce(t, s, q, path, p) } else { self.check(e, p, path) };
        if !self.l.o.inferable(r) { let t = self.form_ty(path, p); r = self.l.o.mk(AN::Ann(t, r)) }
        let mut keep: Vec<E> = vec![];
        for &y in bound.iter().rev() { if self.occurs(y, e) || keep.iter().any(|&z| self.occurs(y, self.cx.local_type(z))) { keep.push(y) } }
        for y in keep { let (v, t) = (self.v(y, false), self.local_ty(y, false)); r = self.l.o.mk(AN::TLam(v, t, r)) }
        Some(r)
    }
    /// t, the text of the lemma's use e: a call inside a list wants its goal written.
    fn kept(&mut self, e: E, t: A) -> A {
        let (f, args) = self.cx.spine(e);
        let Const(c, ls) = self.cx.n(f) else { return t };
        let sig = self.use_sig(c, ls).1;
        let (ty, base) = (self.cx.const_type(c, ls), self.cx.above(&[e]));
        let xs = self.cx.open_pis(ty, base, args.len().min(sig.params.len())).0;
        let mut names = vec![];
        for i in 0..xs.len() { if matches!(sig.params[i].kind, PK::Proof(_)) && sig.params[i].mode != Mode::Inst && !self.plain(args[i]) {
            let a = self.cx.local_type(xs[i]);
            for j in 0..i { if sig.params[j].kind == PK::Data && sig.params[j].mode == Mode::Implicit && self.occurs(xs[j], a)
                && !(j..xs.len()).any(|k| sig.params[k].mode == Mode::Explicit && self.occurs(xs[j], self.cx.local_type(xs[k])) && (sig.params[k].kind == PK::Data || self.plain(args[k]))) { names.push(self.l.o.sym(&sig.params[j].name)) } }
        } }
        fn go(o: &mut Out, a: A, names: &[Sym]) -> A { match o.n(a) {
            AN::App(f, x) => { let f = go(o, f, names); o.app(f, x) }
            AN::Mark(k, f) => { let f = go(o, f, names); o.mk(AN::Mark(k, f)) }
            AN::Named(f, m, l, x) => { let (f, x) = (go(o, f, names), if m == Mode::Implicit && names.contains(&l) { o.raw("ikeep$", &[x]) } else { x }); o.mk(AN::Named(f, m, l, x)) }
            _ => a } }
        if names.is_empty() { t } else { go(&mut self.l.o, t, &names) }
    }
    /// A call whose result shows an argument as it stands: the goal tells it.
    fn blanked(&mut self, e: E, p: E, s: Sh) -> Option<A> {
        let (f, args) = self.cx.spine(e);
        if args.is_empty() || !self.plain(e) || self.cx.head_const(f).is_some_and(|c| crate::dec_elim::rule(c).is_some()) { return None }
        let (mut ty, mut xs, l) = (self.cx.quiet(|c| c.infer(f)), vec![], self.cx.above(&[e]));
        for i in 0..args.len() {
            let w = if let Pi(..) = self.cx.n(ty) { ty } else { self.cx.quiet(|c| c.whnf(ty)) };
            let Pi(d, b) = self.cx.n(w) else { return None };
            xs.push(self.cx.local(l + i as u32, d, 0));
            ty = self.cx.inst(b, &xs[i..]);
        }
        let r = self.view(ty);
        if !["Eq", "LE.le", "LT.lt", "Membership.mem", "Dvd.dvd"].iter().any(|h| self.cx.is(r, h)) || self.cx.head_const(r) != { let v = self.view(p); self.cx.head_const(v) } { return None }
        let ys = self.cx.spine(r).1;
        let told: Vec<E> = (0..args.len()).filter(|&i| ys[ys.len() - 2..].contains(&xs[i]) && self.words(args[i]) >= 4).map(|i| args[i]).collect();
        if told.is_empty() { return None }
        let k = self.site(e, "blank")?;
        let (t, u, q) = self.infer(e);
        if s == EL && u == self.path() && self.has_shape(u, p) { let r = self.check(e, p, u); return Some(self.to_el(r, u, p)) }
        if u != s || !self.same_form(s, q, p) { return None }
        let (vals, blank): (Vec<A>, A) = (told.iter().map(|&x| self.val(x)).collect(), self.l.o.global("_", ""));
        fn go(o: &mut Out, a: A, vals: &[A], blank: A) -> A { match o.n(a) {
            AN::App(f, x) => { let f = go(o, f, vals, blank); o.app(f, if vals.contains(&x) { blank } else { x }) }
            AN::Mark(k, f) => { let f = go(o, f, vals, blank); o.mk(AN::Mark(k, f)) }
            AN::Named(f, m, l, x) => { let f = go(o, f, vals, blank); o.mk(AN::Named(f, m, l, x)) }
            _ => a } }
        let r = go(&mut self.l.o, t, &vals, blank);
        (r != t).then(|| { let r = self.l.o.raw("c$:", &[r]); self.mark(k, r) })
    }
    /// An entry of a list, and whether it is turned.
    fn entry(&mut self, e: E, mut rev: bool, bound: &[E], general: bool, goal: Option<E>) -> Option<(A, bool)> {
        let mut e = self.strip(e);
        e = self.open_aux(e);
        while let (K::Symm, xs) = self.kd(e) { e = self.strip(xs[3]); rev = !rev }
        if let (K::Propext, xs) = self.kd(e) { let h = self.strip(xs[2]); if let (K::IffSymm, ys) = self.kd(h) { let q = self.lcall("propext", None, &[ys[0], ys[1], ys[2]]); return self.entry(q, !rev, bound, general, goal) } }
        if general {
            let r = match self.as_eqn(e) { Some((h, _)) => self.pattern(h, true, false, rev, bound, goal, 0), None => if self.kd(e).0 == K::No || !matches!(self.kd(e).0, K::Propext | K::EqTrue | K::EqFalse | K::OfTrue | K::Ctx) { self.pattern(e, false, false, rev, bound, goal, 0) } else { None } };
            if let Some(r) = r { return Some((r, rev)) }
        }
        Some((self.whole(e, bound)?, rev))
    }
    /// word L, word L t, or word L at h
    pub fn tactic(&mut self, word: &str, es: &[(A, bool)], last: Option<A>, at: bool) -> A {
        if let ("rw", Some(mut t)) = (word, last) {
            while let AN::Mark(_, x) = self.l.o.n(t) { t = x }
            if let Some((more, last, _)) = self.l.dec.rw.calls.get(&t).filter(|c| c.2 == at).cloned() { return self.tactic(word, &if at { [&more, es].concat() } else { [es, &more].concat() }, last, at) }
        }
        let r = self.call_text(word, es, last, at);
        if word == "rw" { self.l.dec.rw.calls.insert(r, (es.to_vec(), last, at)); } else if !at { self.l.dec.rw.simps.insert(r, (es.to_vec(), last)); }
        r
    }
    fn call_text(&mut self, word: &str, es: &[(A, bool)], last: Option<A>, at: bool) -> A {
        let mut s = format!("{}{word} ", if at { 'i' } else { 'c' });
        if let [(_, false)] = es { s.push_str("$;") } else { s = s + "(" + &es.iter().map(|e| if e.1 { "← $," } else { "$," }).collect::<Vec<_>>().join(", ") + ")" }
        let mut xs: Vec<A> = es.iter().map(|e| e.0).collect();
        if let Some(t) = last { s.push_str(if at { " at $;" } else { " $" }); xs.push(t) }
        self.l.o.raw(&s, &xs)
    }
    /// The list of simp for some trees; None if the trees are too small to gain.
    fn simp_list(&mut self, e: E, trees: &[E], spans: &[(E, E)]) -> Option<(u64, Vec<(A, bool)>)> { self.l.dec.rw.spans = spans.to_vec(); let r = self.list(e, trees, 1, None)?; Some((r.0, r.2)) }
    /// Equal with nothing unfolded but what is open everywhere.
    fn openly_same(&mut self, a: E, b: E, steps: u64) -> bool { self.cx.openly(1, |_| ()); self.cx.cheaply(a, b, steps) }
    fn solve(&mut self, p: E, e: E, xs: &[E], to: &mut Map<E, E>) -> bool {
        if xs.contains(&p) { if self.cx.loose(e) > 0 { return false } let v = *to.entry(p).or_insert(e); return v == e || self.openly_same(v, e, 2000) }
        if p == e || self.cx.level(p) < self.cx.level(xs[0]) { return true }
        if let Lam(_, b) = self.cx.n(p) { if let App(g, y) = self.cx.n(b) { if self.cx.n(y) == Var(0) && xs.contains(&g) { return self.solve(g, e, xs, to) } } }
        let ((f, ys), (g, zs)) = (self.cx.spine(p), self.cx.spine(e));
        match (self.cx.n(f), self.cx.n(g)) {
            (Const(c, _), Const(d, _)) if c == d && ys.len() == zs.len() => {
                let bs = env().binders(decl(c).ty);
                (0..ys.len()).rev().all(|i| if bs.get(i).is_some_and(|b| b.1 != Bi::Explicit) { let mut t = to.clone(); if self.solve(ys[i], zs[i], xs, &mut t) { *to = t } true } else { self.solve(ys[i], zs[i], xs, to) })
            }
            (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) if ys.is_empty() && zs.is_empty() => self.solve(a, c, xs, to) && self.solve(b, d, xs, to),
            (Local(..), _) if xs.contains(&f) && zs.len() >= ys.len() => { let k = zs.len() - ys.len(); let h = self.cx.apps(g, &zs[..k]); self.solve(f, h, xs, to) && (0..ys.len()).all(|i| self.solve(ys[i], zs[k + i], xs, to)) }
            (Proj(_, i, a), Proj(_, j, b)) if i == j && ys.len() == zs.len() => self.solve(a, b, xs, to) && (0..ys.len()).all(|i| self.solve(ys[i], zs[i], xs, to)),
            _ => false,
        }
    }
    /// The constants at the heads of the explicit arguments of c's left side.
    fn rfl_keys(&mut self, c: Name) -> std::sync::Arc<Vec<(usize, Name)>> {
        static KEYS: LazyLock<std::sync::RwLock<Map<Name, std::sync::Arc<Vec<(usize, Name)>>>>> = LazyLock::new(Default::default);
        if let Some(r) = KEYS.read().unwrap().get(&c) { return r.clone() }
        let mut cx = Cx::default();
        let own: Vec<L> = decl(c).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let ls = cx.levels(&own);
        let mut t = cx.const_type(c, ls);
        while let Pi(_, b) = cx.n(t) { t = b }
        let (f, xs) = cx.spine(cx.spine(t).1[1]);
        let bs = cx.head_const(f).map_or(vec![], |h| env().binders(decl(h).ty));
        let r = std::sync::Arc::new(xs.iter().enumerate().filter(|(i, _)| bs.get(*i).is_none_or(|b| b.1 == Bi::Explicit)).filter_map(|(i, &x)| Some((i, cx.head_const(x)?))).collect::<Vec<_>>());
        KEYS.write().unwrap().insert(c, r.clone());
        r
    }
    /// The lemma c at e, and what e becomes.
    fn rfl_at(&mut self, c: Name, e: E) -> Option<(E, E)> {
        let own: Vec<L> = decl(c).levels.iter().map(|&u| self.cx.lmk(LN::Param(u))).collect();
        let ls = self.cx.levels(&own);
        let (ty, base) = (self.cx.const_type(c, ls), self.cx.above(&[e]));
        let (xs, r) = self.cx.open_pis(ty, base, usize::MAX);
        let (lhs, mut to) = (self.cx.spine(r).1[1], Map::default());
        if !xs.is_empty() && !self.solve(lhs, e, &xs, &mut to) { return None }
        for &x in xs.iter().rev() { if let Some(&v) = to.get(&x) { let (a, t) = (self.cx.local_type(x), self.cx.quiet(|c| c.infer(v))); let mut m = to.clone(); if self.solve(a, t, &xs, &mut m) { to = m } } }
        let args: Vec<E> = xs.iter().map(|x| to.get(x).copied()).collect::<Option<_>>()?;
        let mut lv: Map<Name, L> = Map::default();
        for (&x, &v) in xs.iter().zip(&args) { let (a, t) = (self.cx.local_type(x), self.cx.quiet(|c| c.infer(v))); self.levels_of(a, t, &mut lv) }
        self.levels_of(lhs, e, &mut lv);
        let lv: Vec<L> = decl(c).levels.iter().map(|u| lv.get(u).copied()).collect::<Option<_>>()?;
        let h = self.cx.konst(c, &lv);
        let mut t = self.cx.quiet(|k| k.infer(h));
        for (i, &v) in args.iter().enumerate() {
            let Pi(d, b) = self.cx.n(t) else { return None };
            let (d, u) = (self.cx.inst(d, &args[..i]), self.cx.quiet(|c| c.infer(v)));
            if !self.openly_same(d, u, 5000) { return None }
            t = b
        }
        let t = self.cx.inst(t, &args);
        let ys = self.cx.spine(t).1;
        self.openly_same(ys[1], e, 5000).then(|| (self.cx.apps(h, &args), self.cx.head_beta(ys[2])))
    }
    fn levels_of(&mut self, p: E, e: E, r: &mut Map<Name, L>) {
        fn go(c: &Cx, p: L, l: L, r: &mut Map<Name, L>) { match (c.ln(p), c.ln(l)) { (LN::Param(u), _) => { r.entry(u).or_insert(l); } (LN::Succ(a), LN::Succ(b)) => go(c, a, b, r), _ => {} } }
        let ((f, ys), (g, zs)) = (self.cx.spine(p), self.cx.spine(e));
        match (self.cx.n(f), self.cx.n(g)) {
            (Sort(a), Sort(b)) => go(&self.cx, a, b, r),
            (Const(c, a), Const(d, b)) if c == d => { for (x, y) in self.cx.ls(a).into_iter().zip(self.cx.ls(b)) { go(&self.cx, x, y, r) } for (y, z) in ys.into_iter().zip(zs) { self.levels_of(y, z, r) } }
            (Pi(a, b), Pi(c, d)) | (Lam(a, b), Lam(c, d)) => { self.levels_of(a, c, r); self.levels_of(b, d, r) }
            _ => {}
        }
    }
    /// e, rewritten as dsimp does by the lemmas in only, or by all; the steps go to used.
    fn dsimp(&mut self, e: E, only: Option<&[Name]>, bound: &mut Vec<E>, used: &mut Vec<Leaf>, seen: &mut Map<E, E>, fuel: &mut u32) -> E {
        if *fuel == 0 || !matches!(self.cx.n(e), App(..) | Lam(..) | Pi(..) | Proj(..)) { return e }
        if let Some(&r) = seen.get(&e) { return r }
        *fuel -= 1;
        let r = match self.cx.n(e) {
            n @ (Lam(a, b) | Pi(a, b)) => {
                let (g, es): (u32, Vec<E>) = (self.first_tag(a), [e].iter().chain(bound.last()).copied().collect());
                let x = self.fresh(e, a, g, &es);
                let (a2, b) = (if let Pi(..) = n { self.dsimp(a, only, bound, used, seen, fuel) } else { a }, self.cx.inst(b, &[x]));
                bound.push(x);
                let b = self.dsimp(b, only, bound, used, seen, fuel);
                bound.pop();
                let b = self.cx.abstr(b, &[x]);
                self.cx.remk(e, if let Pi(..) = n { Pi(a2, b) } else { Lam(a, b) })
            }
            Proj(s, i, x) => { let x = self.dsimp(x, only, bound, used, seen, fuel); self.cx.mk(Proj(s, i, x)) }
            _ => {
                let (f, xs) = self.cx.spine(e);
                let bs = self.cx.head_const(f).map_or(vec![], |c| env().binders(decl(c).ty));
                let ys: Vec<E> = xs.iter().enumerate().map(|(i, &x)| if bs.get(i).is_some_and(|b| b.1 != Bi::Explicit) || self.cx.is_proof(x) { x } else { self.dsimp(x, only, bound, used, seen, fuel) }).collect();
                let mut r = self.cx.beta(f, &ys);
                let (f, ys) = self.cx.spine(r);
                let all: &[(Name, usize)] = self.cx.head_const(f).and_then(|c| RFL.get(&c)).map_or(&[], |v| &v[..]);
                let before = r;
                for &(c, n) in all {
                    if n > ys.len() || only.is_some_and(|o| !o.contains(&c)) || !self.earlier(c) { continue }
                    if self.rfl_keys(c).iter().any(|&(i, k)| self.cx.head_const(ys[i]) != Some(k)) { continue }
                    if *fuel == 0 { break }
                    *fuel -= 1;
                    let x = self.cx.apps(f, &ys[..n]);
                    let Some((h, y)) = self.rfl_at(c, x) else { continue };
                    used.push(Leaf { e: h, rev: false, bound: bound.clone(), from: x, to: y });
                    let y = self.cx.beta(y, &ys[n..]);
                    r = self.dsimp(y, only, bound, used, seen, fuel);
                    break
                }
                // a field of what unfolds by itself is looked into
                if let (true, Some(p)) = (r == before, self.cx.head_const(f).and_then(|c| decl(c).proj).filter(|p| !p.class && ys.len() > p.params)) {
                    let (g, zs) = self.cx.spine(ys[p.params]);
                    let y = match self.cx.n(g) {
                        Const(c, _) if c == p.ctor => zs.get(p.params + p.index).map(|&v| self.cx.beta(v, &ys[p.params + 1..])),
                        Const(c, ls) if { let d = decl(c); matches!(d.kind, Kind::Def(..)) && !d.matcher && !d.aux_rec && d.structural.is_none() && !d.wf && !sealed(c) } => {
                            let x = if decl(c).proj.is_some() { let x = ys[p.params]; self.cx.openly(5000, |c| c.whnf_core(x)).filter(|&w| w != x) } else {
                                let u = crate::level::resolve(&mut self.cx, c, ls);
                                if self.open.is_some_and(|o| o.contains(&u.item)) { self.cx.const_value(c, ls).map(|v| self.cx.beta(v, &zs)) } else { None } };
                            x.map(|x| self.cx.apps(f, &[&ys[..p.params], &[x], &ys[p.params + 1..]].concat()))
                        }
                        _ => None,
                    };
                    if let Some(y) = y { let n = used.len(); let y = self.dsimp(y, only, bound, used, seen, fuel); if used.len() > n || self.cx.head_const(g) == Some(p.ctor) { r = y } }
                }
                if let (true, Const(c, ls)) = (r == before, self.cx.n(f)) { if self.l.dec.rw.delta.contains(&c) && only.is_none_or(|o| o.contains(&c)) { if let Some(v) = self.cx.const_value(c, ls) {
                    used.push(Leaf { e: f, rev: true, bound: vec![], from: NONE, to: NONE });
                    let y = self.cx.beta(v, &ys);
                    r = self.dsimp(y, only, bound, used, seen, fuel);
                } } }
                r
            }
        };
        seen.insert(e, r);
        r
    }
    /// Lean went from u to v by computing: by lemmas that hold by rfl, which join the list, or else by what the trace opens.
    fn gap(&mut self, u: E, v: E, bound: &mut Vec<E>, r: &mut Vec<Leaf>) -> bool {
        if u == v || self.cx.head_beta(u) == self.cx.head_beta(v) { return true }
        if self.l.dec.rw.near.contains(&(u, v)) { return true }
        if self.openly_same(u, v, 20_000) { self.l.dec.rw.near.insert((u, v)); return true }
        self.l.dec.rw.sought += 1;
        if self.l.dec.rw.sought > 60 || self.words(u) > 600 { return self.soft(u, v) }
        let mut run = |t: &mut Tr, only: Option<&[Name]>| {
            let (mut used, mut seen, mut fuel) = (vec![], Map::default(), 1200);
            let x = t.dsimp(u, only, bound, &mut used, &mut seen, &mut fuel);
            if t.openly_same(x, v, 20_000) { return Some(used) }
            let mut back = vec![];
            let y = t.dsimp(v, only, bound, &mut back, &mut seen, &mut fuel);
            let ahead: Set<E> = used.iter().map(|l| t.cx.head(l.e)).collect();
            used.extend(back.into_iter().rev().map(|l| Leaf { rev: !ahead.contains(&t.cx.head(l.e)) && !t.cx.is(l.e, "Quiver.Hom.unwrap"), ..l }));
            t.openly_same(x, y, 20_000).then_some(used)
        };
        if self.l.dec.rw.gaps > 1 {
            let m = self.cx.mark();
            self.cx.defeq(u, v);
            let t = self.cx.take(m);
            let mut ds = self.cx.shut_names(t);
            ds.retain(|&c| { let d = decl(c); d.structural.is_none() && !d.wf && d.proj.is_none() && env().former(d.ty) != Some(true) && !env().casts.contains(&c) && !env().heads.contains(&c) });
            self.l.dec.rw.delta = ds;
        }
        if self.l.dec.rw.gaps > 1 { if let Some(mut used) = run(self, None) {
            let mut names: Vec<Name> = used.iter().filter_map(|l| self.cx.head_const(l.e)).collect();
            names.sort(); names.dedup();
            if names.len() > 14 { return self.soft(u, v) }
            names.sort_by_key(|&c| (matches!(decl(c).kind, Kind::Thm(_)), c));
            for c in names.clone() { let less: Vec<Name> = names.iter().copied().filter(|&d| d != c).collect(); if let Some(x) = run(self, Some(&less)) { (names, used) = (less, x) } }
            if self.l.dec.rw.gaps > 2 || !used.iter().any(|l| l.from != NONE && { let t = self.cx.quiet(|c| c.infer(l.from)); matches!(self.cx.n(t), Sort(_)) }) {
                for l in used { if l.from == NONE { let t = self.cx.unfold_trace(l.e); self.cx.push(t) } else { self.l.dec.rw.bridged.insert(l.e); r.push(l) } }
                return true
            }
        } }
        if self.soft(u, v) { return true }
        // no line serves for a step by K
        self.l.dec.rw.gaps == 1 && { self.l.dec.rw.gaps = 2; let ok = self.gap(u, v, bound, r); self.l.dec.rw.gaps = 1; ok }
    }
    /// Lean has a ≡ b by a step that antt does not take: the lemmas that hold by rfl, and whether a moves, and b.
    fn by_rfl(&mut self, a: E, b: E) -> Option<(u64, Vec<(A, bool)>, [bool; 2])> {
        let pair = self.cx.app(a, b);
        let k = self.site(pair, "rfl")?;
        let mut ls = vec![];
        self.l.dec.rw.gaps = 3;
        let ok = self.gap(a, b, &mut vec![], &mut ls);
        self.l.dec.rw.gaps = 0;
        if !ok || ls.is_empty() { return None }
        let (both, mut es) = ([false, true].map(|x| ls.iter().any(|l| l.rev == x)), vec![]);
        for l in &ls { let x = self.entry(l.e, false, &l.bound, true, None)?; if !es.contains(&x) { es.push(x) } }
        Some((k, es, both))
    }
    fn by_k(&mut self, a: E, b: E) -> bool { let m = self.cx.mark(); let r = self.cx.defeq(a, b); let t = self.cx.take(m); r && self.cx.hard_kinds(t) & 1 != 0 && !self.cx.unboxes(t) }
    /// x = y by rfl, at each argument or by the type's ext.
    fn apart_rfl(&mut self, ys: &[E]) -> Option<E> {
        let ty = ys[0];
        let w = self.cx.quiet(|c| c.whnf(ty));
        let refl = |t: &mut Tr, q: E| {
            let l = t.cx.above(&[q]);
            let (xs, r) = t.cx.open_pis(q, l, usize::MAX);
            let zs = t.cx.spine(r).1;
            if t.cx.head_const(r) != Some(t.known.eq) || zs.len() != 3 || !t.cx.quiet(|c| c.defeq(zs[1], zs[2])) { return None }
            let h = t.lcall("Eq.refl", Some(zs[0]), &zs[..2]);
            Some(t.cx.bind(Lam, &xs, h))
        };
        if let Pi(a, b) = self.cx.n(w) {
            if !self.soft(ty, w) { return None }
            let x = self.cx.local(self.cx.above(ys), a, 0);
            let (fam, bx, u, v) = (self.cx.remk(w, Lam(a, b)), self.cx.inst(b, &[x]), self.cx.beta(ys[1], &[x]), self.cx.beta(ys[2], &[x]));
            let q = self.eq_of(bx, u, v);
            let q = self.cx.bind(Pi, &[x], q);
            let (h, ls) = (refl(self, q)?, [a, bx].map(|t| self.cx.quiet(|c| c.sort_of(t))));
            return Some(self.cx.call("funext", &ls, &[a, fam, ys[1], ys[2], h]));
        }
        let (f, ps) = self.cx.spine(w);
        let Const(ind, ls) = self.cx.n(f) else { return None };
        let ext = find(&format!("{}.ext", show(ind))).filter(|&c| self.earlier(c) && matches!(decl(c).kind, Kind::Thm(_)))?;
        let own: Vec<L> = decl(ext).levels.iter().map(|&u| self.cx.lmk(LN::Param(u))).collect();
        let own = self.cx.levels(&own);
        let t = self.cx.const_type(ext, own);
        let bs = self.cx.open_pis(t, 1, usize::MAX).0;
        let at = bs.iter().position(|&b| self.cx.head_const(self.cx.local_type(b)) == Some(ind))?;
        let (g, qs) = self.cx.spine(self.cx.local_type(bs[at]));
        let Const(_, l2) = self.cx.n(g) else { unreachable!() };
        let (l2, l1) = (self.cx.ls(l2), self.cx.ls(ls));
        let lv: Vec<L> = decl(ext).levels.iter().map(|&u| l2.iter().position(|&l| self.cx.ln(l) == LN::Param(u)).map(|i| l1[i])).collect::<Option<_>>()?;
        let mut args: Vec<E> = bs[..at].iter().map(|b| qs.iter().position(|p| p == b).map(|i| ps[i])).collect::<Option<_>>()?;
        args.extend(&ys[1..]);
        let h = self.cx.konst(ext, &lv);
        let mut t = self.cx.quiet(|c| c.infer(h));
        for _ in 0..args.len() { let Pi(_, b) = self.cx.n(t) else { return None }; t = b }
        while let Pi(d, b) = self.cx.n(t) { let d = self.cx.inst(d, &args); args.push(refl(self, d)?); t = b }
        (args.len() > at + 2).then(|| self.cx.apps(h, &args))
    }
    /// The proof x of from, as one of to, both read as codes.
    pub fn cast_by_rfl(&mut self, x: A, from: E, to: E) -> Option<A> {
        let m = self.cx.mark();
        let r = attempt(|| {
            let (k, es, both) = self.by_rfl(to, from)?;
            let x = if !both[1] { x } else if self.l.o.inferable(x) { self.tactic("simp", &es, Some(x), true) } else { return None };
            let r = if both[0] { self.tactic("simp", &es, Some(x), false) } else { x };
            Some(self.mark(k, r))
        }).ok().flatten();
        if r.is_none() { self.cx.drop_to(m) }
        r
    }
    fn replace(&mut self, e: E, a: E, b: E) -> E {
        fn go(c: &mut Cx, e: E, a: E, x: E, seen: &mut Map<E, E>) -> E {
            if e == a { return x }
            if c.level(e) < c.level(a) || matches!(c.n(e), Local(..)) { return e }
            if let Some(&r) = seen.get(&e) { return r }
            let m = c.n(e).map(|y, _| go(c, y, a, x, seen));
            let r = c.remk(e, m);
            seen.insert(e, r);
            r
        }
        let (t, l) = (self.cx.quiet(|c| c.infer(a)), self.cx.above(&[e, a, b]));
        let x = self.cx.local(l, t, 0);
        let r = go(&mut self.cx, e, a, x, &mut Map::default());
        self.cx.subst(r, &[x], &[b])
    }
    /// The leaves as steps of rw, one after the other, if they take a to b.
    fn in_turn(&mut self, ls: &[Leaf], a: E, b: E) -> Option<Vec<(usize, E)>> {
        let (mut now, mut r) = (a, vec![]);
        for (i, l) in ls.iter().enumerate() {
            if l.bound.iter().any(|&y| self.occurs(y, l.e)) { return None }
            let (x, y) = if l.from == NONE { let s = self.sides(l.e)?; (s[1], s[2]) } else { (l.from, l.to) };
            let (x, y) = if l.rev { (y, x) } else { (x, y) };
            if self.cx.loose(x) > 0 || self.cx.loose(y) > 0 { return None }
            if !self.occurs_in(x, now) { if ls[..i].iter().any(|k| k.e == l.e) { continue } return None }
            r.push((i, now));
            now = self.replace(now, x, y);
        }
        (now == b || self.cx.head_beta(now) == self.cx.head_beta(b)).then_some(r)
    }
    /// The word and its list. ends: the goal before and after, where rw may serve.
    fn list(&mut self, e: E, trees: &[E], least: usize, ends: Option<(E, E)>) -> Option<(u64, &'static str, Vec<(A, bool)>)> {
        let m = self.cx.mark();
        let eqn = self.l.dec.rw.eqn.take();
        let r = self.list_in(e, trees, least, ends, eqn);
        if r.is_none() && self.l.dec.rw.made.is_none() { self.cx.drop_to(m) }
        r
    }
    fn list_in(&mut self, e: E, trees: &[E], least: usize, ends: Option<(E, E)>, eqn: Option<(E, E, Sh)>) -> Option<(u64, &'static str, Vec<(A, bool)>)> {
        let short = if self.l.dec.rw.parts.contains(&e) { None } else { self.site(e, "simp") };
        let spans = std::mem::take(&mut self.l.dec.rw.spans);
        let spans = match ends { Some(x) => vec![x], None => spans };
        let merge = std::mem::take(&mut self.l.dec.rw.merge);
        self.l.dec.rw.broken = false;
        let ls = self.all_tips(trees, &spans, merge && short.is_some());
        // a step by K that no lemma takes: no list serves
        if std::mem::take(&mut self.l.dec.rw.broken) { return None }
        self.list_of(e, ls, short, least, ends, eqn)
    }
    fn all_tips(&mut self, trees: &[E], spans: &[(E, E)], merge: bool) -> Vec<Leaf> {
        let mut ls = vec![];
        self.l.dec.rw.merge = merge;
        self.l.dec.rw.gaps = if self.l.dec.rw.thin { 3 } else { 1 };
        let mut now = NONE;
        for (i, &t) in trees.iter().enumerate() {
            if let Some(x) = spans.get(i) { now = x.0 }
            let s = self.sides(t);
            if let (Some(s), true) = (s, now != NONE) { if !self.gap(now, s[1], &mut vec![], &mut ls) && self.by_k(now, s[1]) { self.l.dec.rw.broken = true } }
            self.tips(t, false, &mut vec![], &mut ls);
            now = s.map_or(NONE, |s| s[2]);
            let end = if spans.len() == 1 { spans.first().filter(|_| i + 1 == trees.len()) } else { spans.get(i) };
            if let (Some(x), true) = (end, now != NONE) { self.gap(now, x.1, &mut vec![], &mut ls); }
        }
        self.l.dec.rw.gaps = 0;
        self.l.dec.rw.merge = false;
        ls
    }
    fn list_of(&mut self, e: E, mut ls: Vec<Leaf>, short: Option<u64>, least: usize, ends: Option<(E, E)>, eqn: Option<(E, E, Sh)>) -> Option<(u64, &'static str, Vec<(A, bool)>)> {
        if ls.iter().filter(|l| !self.idle(l.e)).count() < least.max(1) { return None }
        if let (Some((a, b)), Some(k), true) = (ends, self.site(e, "turn"), ls.len() <= 40) {
            if let Some(steps) = self.in_turn(&ls, a, b) {
                let heads: Set<E> = steps.iter().map(|s| { let mut x = ls[s.0].e; if let (K::Propext | K::EqTrue | K::EqFalse, ys) = self.kd(x) { x = *ys.last().unwrap() } self.cx.head(x) }).collect();
                let laws = steps.iter().filter(|s| self.cx.head_const(ls[s.0].e).is_some_and(|c| LOGIC.contains(&c))).count();
                if short.is_none() || steps.len() <= heads.len() + 1 && laws < 2 {
                    let mut r = vec![];
                    for (i, now) in steps {
                        if self.idle(ls[i].e) { continue }
                        let (k, general) = match self.site(ls[i].e, "rw0") { Some(k) => (k, true), None => (k, false) };
                        let (x, rev) = self.entry(ls[i].e, ls[i].rev, &[], general, Some(now))?;
                        r.push((if general { self.mark(k, x) } else { x }, rev));
                    }
                    return Some((k, "rw", r));
                }
            }
        }
        // steps by ap come before a list that is written out
        if let (None, Some((r, p, s))) = (short, eqn) { self.l.dec.rw.made = self.rule(|t| t.straight(e, r, p, s)); if self.l.dec.rw.made.is_some() { return None } }
        let (k, general) = match short { Some(k) => (k, true), None => (self.site(e, "simp1")?, false) };
        ls.retain(|l| !self.idle(l.e));
        let ahead: Set<Option<Name>> = ls.iter().filter(|l| !l.rev).map(|l| self.cx.head_const(l.e)).collect();
        ls.retain(|l| !(l.rev && self.l.dec.rw.bridged.contains(&l.e) && ahead.contains(&self.cx.head_const(l.e))));
        if ls.iter().any(|l| self.grows(l)) { return None }
        let mut r = vec![];
        let others = self.takes(&ls);
        let law = |t: &Tr, l: &Leaf| t.cx.head_const(l.e).filter(|c| LOGIC.contains(c) && !l.rev);
        if general && ls.iter().filter_map(|l| law(self, l)).collect::<Set<_>>().len() > 1 { ls.retain(|l| law(self, l).is_none()); ls.push(Leaf { e: NONE, rev: false, bound: vec![], from: NONE, to: NONE }) }
        for l in &ls {
            if l.e == NONE { r.push((self.l.o.global("logicᵖ", ""), false)); continue }
            let head = |t: &mut Tr, mut x: E| { while let (K::Propext | K::Symm | K::IffSymm, ys) = t.kd(x) { x = t.strip(*ys.last().unwrap()) } t.cx.head(x) };
            let h = head(self, l.e);
            self.l.dec.rw.force = l.bound.iter().any(|&y| self.occurs(y, l.e)) || ls.iter().any(|k| k.e != NONE && { let g = head(self, k.e); k.e != l.e && g == h || self.cx.head_const(g).is_some_and(|c| show(c).ends_with("_left_comm")) });
            self.l.dec.rw.others = others.clone();
            let x = self.entry(l.e, l.rev, &l.bound, general, None);
            (self.l.dec.rw.force, self.l.dec.rw.others) = (false, vec![]);
            let x = x?; if !r.contains(&x) { r.push(x) }
        }
        if r.iter().any(|x| r.contains(&(x.0, !x.1))) { return None }
        Some((k, "simp", r))
    }
    fn links(&mut self, e: E, r: &mut Vec<E>) {
        let e = self.strip(e);
        match self.kd(e) { (K::Trans, xs) => { self.links(xs[4], r); self.links(xs[5], r) } _ => r.push(e) }
    }
    fn chain(&mut self, e: E, r: &mut Vec<E>) {
        let e = self.strip(e);
        match self.kd(e) { (K::Trans, xs) => { self.chain(xs[4], r); self.chain(xs[5], r) } (K::Refl, _) => {} _ => r.push(e) }
    }
    /// A congruence at the root: the function, and the trees of its last arguments (None: it stays).
    fn root(&mut self, e: E) -> Option<(E, Vec<Option<E>>)> {
        let e = self.strip(e);
        match self.kd(e) {
            (K::Arg, xs) => {
                if let Lam(_, b) = self.cx.n(xs[4]) {
                    let (f, ys) = self.cx.spine(b);
                    if self.cx.loose(f) > 0 { return None }
                    let hole = self.cx.mk(Var(0));
                    return Some((f, ys.iter().map(|&y| if y == hole { Some(xs[5]) } else if self.cx.loose(y) > 0 { Some(NONE) } else { None }).collect()));
                }
                let (f, ys) = self.cx.spine(xs[4]);
                Some((f, ys.iter().map(|_| None).chain([Some(xs[5])]).collect()))
            }
            (K::Fun, xs) => { let mut r = self.root(xs[4])?; r.1.push(None); Some(r) }
            (K::Congr, xs) => { let mut r = self.root(xs[6])?; r.1.push(Some(xs[7])); Some(r) }
            (K::Refl, xs) => { let (f, ys) = self.cx.spine(xs[1]); Some((f, ys.iter().map(|_| None).collect())) }
            _ => None,
        }
    }
    /// The steps take both sides of the equation a to one term: one side's steps, then the other's turned round.
    /// mid: what proves the equation that is left, if it is not refl.
    fn by_sides(&mut self, steps: &[E], a: E, mid: Option<E>) -> Option<E> {
        let ys = self.cx.spine(a).1;
        if self.cx.head_const(a) != Some(self.known.eq) || ys.len() != 3 { return None }
        let mut ends: [Option<(E, E)>; 2] = [None, None];
        for &t in steps {
            let (f, ts) = self.root(t)?;
            let (true, &[None, l, r]) = (self.cx.head_const(f) == Some(self.known.eq), &ts[..]) else { return None };
            for (i, h) in [l, r].into_iter().enumerate() { if let Some(h) = h {
                if h == NONE { return None }
                let [_, x, y] = self.sides(h)?;
                ends[i] = Some(match ends[i] { None => (h, y), Some((g, _)) => (self.lcall("Eq.trans", Some(ys[0]), &[ys[0], ys[1 + i], x, y, g, h]), y) });
            } }
        }
        let back = ends[1].map(|(h, y)| self.lcall("Eq.symm", Some(ys[0]), &[ys[0], ys[2], y, h]));
        if let Some(t) = mid { let z = ends[1].map_or(ys[2], |x| x.1); ends[0] = Some((match ends[0] { Some((g, m)) => self.lcall("Eq.trans", Some(ys[0]), &[ys[0], ys[1], m, z, g, t]), None => t }, z)) }
        match (ends[0], back) { (Some((g, m)), Some(h)) => Some(self.lcall("Eq.trans", Some(ys[0]), &[ys[0], ys[1], m, ys[2], g, h])), (Some((g, _)), None) => Some(g), (None, h) => h }
    }
    /// simp has failed at e, and steps by ap may serve.
    fn fell(&mut self, e: E) -> bool { self.site(e, "along").is_some() && self.l.dec.rw.parts.contains(&e) }
    /// The proof r of the equation p, as steps by ap.
    fn straight(&mut self, e: E, r: E, p: E, s: Sh) -> Option<A> {
        let (k, path, [ty, x, y], ys) = (self.site(e, "along")?, self.path(), self.sides(r)?, self.cx.spine(p).1);
        let q = self.eq_of(ty, x, y);
        if !self.has_shape(path, p) || s != path && s != EL || !self.looks(ys[1], x, &mut 500) || !self.looks(ys[2], y, &mut 500) || !self.soft(q, p) { return None }
        if !matches!(self.kd(r).0, K::Trans | K::Symm | K::Arg | K::Congr | K::Fun | K::No) || !self.l.dec.rw.alongs.insert(r) { return None }
        let x = self.onward(r, false, true);
        self.l.dec.rw.alongs.remove(&r);
        let r = self.l.o.raw("c$:", &[x?]);
        let r = if s == EL { self.to_el(r, path, p) } else { r };
        Some(self.mark(k, r))
    }
    fn sided(&mut self, e: E, steps: &[E], a: E, mid: Option<E>, p: E, s: Sh) -> Option<A> {
        let (k, path) = (self.site(e, "sides")?, self.path());
        if !self.soft(a, p) { return None }
        let r = self.by_sides(steps, a, mid)?;
        if self.kd(r).0 == K::Trans { self.l.dec.rw.terms.insert(r); } else { self.l.dec.rw.parts.insert(r); }
        let r = if s == EL && self.has_shape(path, p) { let r = self.check(r, p, path); self.to_el(r, path, p) } else { self.check(r, p, s) };
        Some(self.mark(k, r))
    }
    /// The tree leaves the structure s as it is.
    fn native(&mut self, e: E, s: Sh) -> bool {
        let shape = self.shape(s);
        if shape == Shape::El { return true }
        let mut steps = vec![];
        self.chain(e, &mut steps);
        steps.into_iter().all(|e| {
            let (k, xs) = self.kd(e);
            match (shape, k) {
                (Shape::Pi(d, c), K::Implies) if xs.len() == 6 => d.is_some_and(|d| self.native(xs[4], d)) && self.native(xs[5], c),
                (Shape::Pi(_, c), K::Forall) => { let h = self.strip(xs[3]); matches!(self.cx.n(h), Lam(a, b) if { let x = self.fresh(h, a, DATA, &[h]); let b = self.cx.inst(b, &[x]); self.native(b, c) }) }
                (Shape::Pi(..), _) => false,
                _ => {
                    let Some((f, ts)) = self.root(e) else { return false };
                    if !matches!(self.cx.n(f), Const(..)) { return false }
                    match shape {
                        Shape::And(a, b) | Shape::Or(a, b) | Shape::Iff(a, b) => ts.len() == 2 && [a, b].iter().zip(&ts).all(|(&s, t)| t.is_none_or(|t| if t == NONE { s == EL } else { self.native(t, s) })),
                        Shape::Not(a) => ts.len() == 1 && ts[0].is_none_or(|t| if t == NONE { a == EL } else { self.native(t, a) }),
                        Shape::Ex(b) => b == EL || ts.len() == 2 && ts[1].is_none_or(|t| t != NONE && { let t = self.strip(t); match self.kd(t) {
                            (K::Funext, ys) => { let h = self.strip(ys[4]); matches!(self.cx.n(h), Lam(a, q) if { let g = self.first_tag(a); let x = self.fresh(h, a, g, &[h]); let q = self.cx.inst(q, &[x]); self.native(q, b) }) }
                            _ => false } }),
                        _ => true,
                    }
                }
            }
        })
    }
    /// The iff h as an entry, with the shapes of its sides.
    fn plain_iff(&mut self, h: E, mut rev: bool, bound: &[E]) -> Option<(A, bool, Sh, Sh)> {
        let mut h = self.strip(h);
        while let (K::IffSymm, ys) = self.kd(h) { h = self.strip(ys[2]); rev = !rev }
        if !self.plain(h) { return None }
        let (t, u, _) = self.infer(h);
        let Shape::Iff(a, b) = self.shape(u) else { return None };
        let tied = bound.iter().any(|&y| self.occurs(y, h));
        (self.l.dec.rw.force, self.l.dec.rw.others) = (tied, self.l.dec.rw.plain.clone());
        let mut x = self.pattern(h, false, true, rev, bound, None, 0);
        (self.l.dec.rw.force, self.l.dec.rw.others) = (false, vec![]);
        if x.is_none() && self.cx.head_const(h).is_some_and(|c| matches!(crate::dec_elim::rule(c), Some(crate::dec_elim::R::Twin(_))) || !crate::level::plain(c).is_empty()) {
            let xs = self.cx.spine(h).1;
            let (mut f, mut is) = (t, vec![]);
            loop { match self.l.o.n(f) { AN::Mark(_, g) | AN::App(g, _) => f = g, AN::Named(g, m, l, y) => { if m == Mode::Inst { is.push((l, y)) } f = g } _ => break } }
            if let (AN::Global(g, _), true) = (self.l.o.n(f), !xs.iter().any(|&y| self.cx.is_proof(y) && !self.cx.is_prop(y)) && (tied || !show(self.cx.head_const(h)?).ends_with("comm"))) {
                let e = self.l.o.sym("");
                let mut r = self.l.o.mk(AN::Global(g, e));
                let vs: Set<V> = bound.iter().map(|&y| self.v(y, false)).collect();
                for &(l, y) in is.iter().rev() { let y = if self.l.o.variables(&[y]).is_disjoint(&vs) { y } else { self.l.o.raw("i$", &[y]) }; r = self.l.o.mk(AN::Named(r, Mode::Inst, l, y)) }
                x = Some(r)
            }
        }
        let x = match x { Some(x) => x, None => { if tied { return None } t } };
        Some(if rev { (x, rev, b, a) } else { (x, rev, a, b) })
    }
    /// The entries for a tree over the plain statement of the shape s, and the shape after it. laws: the set logic is wanted.
    fn plain_tree(&mut self, e: E, mut s: Sh, mut now: E, bound: &mut Vec<E>, r: &mut Vec<(A, bool)>, more: &mut Vec<&'static str>) -> Option<Sh> {
        deep();
        let mut steps = vec![];
        self.links(e, &mut steps);
        for e in steps {
            let (mut e, mut rev) = (self.open_aux(e), false);
            let [_, from, to] = self.sides(e)?;
            if now != NONE { self.plain_gap(now, from, bound, r)? }
            now = to;
            if self.l.dec.rw.decode { s = self.decoded_shape(s, from)? }
            let parts = { let v = self.view(from); match self.cx.n(v) { Pi(a, b) => vec![a, b], _ => self.cx.spine(v).1 } };
            if self.kd(e).0 == K::Refl { continue }
            while let (K::Symm, ys) = self.kd(e) { let h = self.strip(ys[3]); if self.kd(h).0 != K::Propext { break } e = h; rev = !rev }
            if self.idle(e) { continue }
            let (k, xs) = self.kd(e);
            let shape = self.shape(s);
            let mut put = |x: (A, bool)| if !r.contains(&x) { r.push(x) };
            let law = self.cx.head_const(e).filter(|c| LOGIC.contains(c)).map(show);
            let (yes, no) = (self.sh(Shape::True), self.sh(Shape::False));
            let of = if k == K::Propext { let h = self.strip(xs[2]); self.cx.head_const(h).map_or("", show) } else { "" };
            let mut next = match (k, law, shape) {
                (_, _, Shape::Pi(Some(a), b)) if of == "imp_self" && a == b && !rev => { more.push("logic"); Some(yes) }
                (_, _, Shape::Pi(Some(a), b)) if of == "imp_false" && b == no && !rev => Some(self.sh(Shape::Not(a))),
                (_, _, Shape::Pi(Some(a), b)) if of == "forall_true_left" && a == yes && !rev => { more.push("logic"); Some(b) }
                (K::Propext, ..) if !{ let h = self.strip(xs[2]); matches!(self.kd(h).0, K::Ctx | K::IffOfEq) } => match self.plain_iff(xs[2], rev, bound) { Some((x, rev, a, b)) if a == s => { put((x, rev)); Some(b) } _ => None },
                (K::EqTrue, ..) if self.plain(xs[1]) => {
                    let (t, u, _) = self.infer(xs[1]);
                    if u != s || !matches!(shape, Shape::El | Shape::Rec | Shape::Ex(_) | Shape::Or(..)) { None } else {
                        let h = self.strip(xs[1]);
                        let tied = bound.iter().any(|&y| self.occurs(y, h));
                        let lemma = (tied || matches!(self.cx.n(self.cx.head(h)), Const(..))) && self.form_lev(s, xs[0]) == "0";
                        match if lemma { self.pattern(h, false, false, false, bound, None, 4) } else { None } { Some(x) => { put((x, false)); more.push("logic"); Some(yes) }
                            None if !tied => { let f = self.l.o.global("↔_true", ""); put((self.l.o.app(f, t), false)); Some(yes) } None => None }
                    }
                }
                (K::EqFalse, ..) if self.plain(xs[1]) && self.has_shape(s, xs[0]) && !self.cx.is(e, "eq_false'") && !bound.iter().any(|&y| self.cx.tag(y) != DATA && self.occurs(y, e)) => {
                    let (q, u) = (self.lcall("Not", None, &xs[..1]), self.sh(Shape::Not(s)));
                    let (t, l, a) = (self.check(xs[1], q, u), self.form_lev(s, xs[0]), self.form_ty(s, xs[0]));
                    let mut x = self.at("↔_false", &l, &[("{a", a), ("", t)]);
                    let mut keep: Vec<E> = vec![];
                    for &y in bound.iter().rev() { if self.occurs(y, e) || keep.iter().any(|&z| self.occurs(y, self.cx.local_type(z))) { keep.push(y) } }
                    for y in keep { let (v, t) = (self.v(y, false), self.local_ty(y, false)); x = self.l.o.mk(AN::TLam(v, t, x)) }
                    put((x, false));
                    Some(no)
                }
                (_, Some(l), _) if s != EL => {
                    let ys = self.cx.spine(e).1;
                    let x = match (l, shape) {
                        ("and_true", Shape::And(a, b)) | ("iff_true", Shape::Iff(a, b)) if b == yes => a,
                        ("true_and", Shape::And(a, b)) | ("true_iff", Shape::Iff(a, b)) | ("true_implies", Shape::Pi(Some(a), b)) if a == yes => b,
                        ("and_false", Shape::And(_, b)) | ("false_and", Shape::And(b, _)) if b == no => no,
                        ("and_self", Shape::And(a, b)) if a == b => a,
                        ("or_true", Shape::Or(_, b)) | ("true_or", Shape::Or(b, _)) | ("implies_true", Shape::Pi(_, b)) if b == yes => yes,
                        ("or_false", Shape::Or(a, b)) | ("false_or", Shape::Or(b, a)) if b == no => {
                            let m = crate::dec_elim::mere(self, a, ys[0])?;
                            let m = if bound.iter().any(|&y| self.occurs(y, e)) { self.l.o.raw("i$", &[m]) } else { m };
                            put((self.at(if l == "or_false" { "∨_false" } else { "false_∨" }, "", &[("⦃m", m)]), false));
                            a
                        }
                        ("or_self", Shape::Or(a, b)) if a == b => {
                            let m = crate::dec_elim::mere(self, a, ys[0])?;
                            let m = if bound.iter().any(|&y| self.occurs(y, e)) { self.l.o.raw("i$", &[m]) } else { m };
                            put((self.at("∨_self", "", &[("⦃ma", m)]), false));
                            more.push("∨_congr");
                            s = a;
                            continue
                        }
                        ("not_true_eq_false", Shape::Not(a)) if a == yes => no,
                        ("not_false_eq_true", Shape::Not(a)) | ("false_implies", Shape::Pi(Some(a), _)) if a == no => yes,
                        ("iff_false", Shape::Iff(a, b)) | ("false_iff", Shape::Iff(b, a)) if b == no => self.sh(Shape::Not(a)),
                        ("iff_self", Shape::Iff(a, b)) if a == b => yes,
                        ("eq_self", Shape::Path) => yes,
                        _ => return None,
                    };
                    more.push("logic");
                    Some(x)
                }
                _ => None,
            };
            if next.is_none() && !matches!(shape, Shape::El | Shape::Rec | Shape::Path) {
                let mut under = |t: &mut Tr, h: E, c: Sh, f: E, r: &mut Vec<(A, bool)>, more: &mut Vec<&'static str>| {
                    let h = t.strip(h);
                    let Lam(a, b) = t.cx.n(h) else { return None };
                    let (g, es): (u32, Vec<E>) = (t.first_tag(a), [h].iter().chain(bound.last()).copied().collect());
                    let x = t.fresh(h, a, g, &es);
                    let b = t.cx.inst(b, &[x]);
                    bound.push(x);
                    let f = t.cx.beta(f, &[x]);
                    let s = t.plain_tree(b, c, f, bound, r, more);
                    bound.pop();
                    s
                };
                let x = match (shape, k) {
                    (Shape::Pi(None, c), K::Forall) => Shape::Pi(None, under(self, xs[3], c, xs[1], r, more)?),
                    (Shape::Ex(b), _) => {
                        let [_, Some(x)] = self.root(e)?.1[..] else { return None };
                        if x == NONE { return None }
                        let x = self.strip(x);
                        let (K::Funext, ys) = self.kd(x) else { return None };
                        let n = (r.len(), more.len());
                        let c = under(self, ys[4], b, parts[1], r, more)?;
                        if c != b || n != (r.len(), more.len()) { more.push("∥∥₁_congr") }
                        Shape::Ex(c)
                    }
                    (Shape::Pi(Some(d), c), K::Ctx) if self.cx.is(e, "implies_congr_ctx") => {
                        let h = self.strip(xs[5]);
                        let Lam(_, b) = self.cx.n(h) else { return None };
                        if self.cx.loose(b) > 0 { return None }
                        Shape::Pi(Some(self.plain_tree(xs[4], d, xs[0], bound, r, more)?), self.plain_tree(b, c, xs[2], bound, r, more)?)
                    }
                    (Shape::Pi(d, c), K::Implies) if xs.len() == 6 => Shape::Pi(match d { Some(d) => Some(self.plain_tree(xs[4], d, xs[0], bound, r, more)?), None => { let h = self.strip(xs[4]); if self.kd(h).0 != K::Refl { return None } None } }, self.plain_tree(xs[5], c, xs[2], bound, r, more)?),
                    _ => {
                        let (f, ts) = self.root(e)?;
                        if !matches!(self.cx.n(f), Const(..)) { return None }
                        let mut at = 0;
                        let mut go = |t: &mut Tr, x: Option<E>, s: Sh| { at += 1; match x { None => Some(s), Some(NONE) => None, Some(x) => t.plain_tree(x, s, *parts.get(at - 1)?, bound, r, more) } };
                        match (shape, &ts[..]) {
                            (Shape::And(a, b), &[x, y]) => Shape::And(go(self, x, a)?, go(self, y, b)?),
                            (Shape::Iff(a, b), &[x, y]) => Shape::Iff(go(self, x, a)?, go(self, y, b)?),
                            (Shape::Or(a, b), &[x, y]) => { let r = Shape::Or(go(self, x, a)?, go(self, y, b)?); more.push("∨_congr"); r }
                            (Shape::Not(a), &[x]) => Shape::Not(go(self, x, a)?),
                            _ => return None,
                        }
                    }
                };
                next = Some(self.sh(x));
            }
            s = match next { Some(s) => s, None => {
                if s != EL && !self.root(e).is_some_and(|r| matches!(self.cx.n(r.0), Const(..))) { return None }
                let mut ls = vec![];
                self.l.dec.rw.gaps = if self.l.dec.rw.thin { 3 } else { 1 };
                self.tips(e, rev, bound, &mut ls);
                self.l.dec.rw.gaps = 0;
                for l in &ls {
                    if self.idle(l.e) { continue }
                    if self.grows(l) { return None }
                    self.l.dec.rw.force = l.bound.iter().any(|&y| self.occurs(y, l.e));
                    let x = self.entry(l.e, l.rev, &l.bound, true, None);
                    self.l.dec.rw.force = false;
                    let x = x?;
                    if !r.contains(&x) { r.push(x) }
                }
                s
            } };
            if s == EL { let c = self.cx.head_const(to); if c == Some(self.known.tru) { s = yes; more.push("logic") } else if c == Some(self.known.fals) { s = no; more.push("logic") } }
            if !self.has_shape(s, to) { return None }
        }
        Some(s)
    }
    fn plain_gap(&mut self, u: E, v: E, bound: &mut Vec<E>, r: &mut Vec<(A, bool)>) -> Option<()> {
