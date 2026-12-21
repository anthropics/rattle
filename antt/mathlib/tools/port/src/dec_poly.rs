// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant whose propositional arguments may be plain statements: a use of a generic item at Prop, or a lemma of logic with a twin in Base.Plain.
use crate::dec_elim::*;
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use std::rc::Rc;

/// Lean's names, the twin, the parameters with a Mere (* the only one, named m), and a flag: i, all are implicit; P, the name of the only one.
pub const TWINS: &[(&str, &str, &str, &str)] = &[
    ("Iff.refl Iff.rfl", "↔_refl", "", "i"),
    ("Iff.symm", "↔_symm", "", ""),
    ("Iff.trans", "↔_trans", "", ""),
    ("and_self_iff", "×_self", "", ""),
    ("Or.imp", "∨_imp", "", ""),
    ("or_congr Iff.or", "∨_congr", "", ""),
    ("Not.imp_symm", "¬_imp_symm", "a", ""),
    ("not_imp_comm Decidable.not_imp_comm", "¬_imp_comm", "a b", ""),
    ("Exists.imp", "∃_imp", "", ""),
    ("exists_congr", "∃_congr", "", ""),
    ("forall_congr'", "Π_congr", "", ""),
    ("Classical.byContradiction by_contradiction by_contra Decidable.byContradiction Decidable.of_not_not of_not_not Classical.by_contradiction Decidable.by_contra", "suppose_not", "*", "P"),
    ("Classical.em Decidable.em em", "∨_em", "*", "P"),
    ("iff_true_intro", "↔_true", "", ""),
    ("iff_false_intro", "↔_false", "", ""),
    ("or_iff_left_of_imp", "∨_iff_left_of_imp", "a", ""),
    ("or_self_iff", "∨_self", "a", ""),
    ("Quot.ind", "quot_ind", "β", ""),
    ("Quot.inductionOn", "quot_induction_on", "motive", ""),
];
type B = Box<Tm>;
/// A shape with holes for the parameters.
pub enum Tm { Fix(Sh), Hole(usize, Vec<E>), Pi(Option<B>, E, B), Two(u8, B, B), Not(B), Ex(E, B) }
pub struct Plan { /** written as a family of propositions */ props: Vec<bool>, arity: Vec<Option<usize>>, params: Vec<Option<Tm>>, res: Tm }

fn spoil(t: &Tr, e: E, ys: &[E], ok: &mut [Option<usize>]) { for (k, &y) in ys.iter().enumerate() { if ok[k].is_some() && mentions(t, e, &[y]) { ok[k] = None } } }
fn template(t: &mut Tr, s: Sh, a: E, ys: &[E], ok: &mut [Option<usize>]) -> Tm {
    let sh = t.shape(s);
    let a = if matches!(sh, Shape::El | Shape::Rec) { a } else { t.view(a) };
    let (f, xs) = t.cx.spine(a);
    let local = |t: &mut Tr, d: E| { let l = t.cx.above(&[a]).max(ys.len() as u32 + 1); t.cx.local(l, d, 0) };
    match sh {
        Shape::El => if let Some(k) = ys.iter().position(|&y| y == f).filter(|&k| ok[k] == Some(xs.len())) { for &x in &xs { spoil(t, x, ys, ok) } return Tm::Hole(k, xs) },
        Shape::Pi(d, c) => {
            let Pi(u, b) = t.cx.n(a) else { unreachable!() };
            let d = match d { Some(d) => Some(Box::new(template(t, d, u, ys, ok))), None => { spoil(t, u, ys, ok); None } };
            let x = local(t, u);
            if d.is_some() && t.cx.loose(b) > 0 { let r = t.cx.inst(b, &[x]); if mentions(t, r, &[x]) { spoil(t, u, ys, ok) } }
            let b = t.cx.inst(b, &[x]);
            return Tm::Pi(d, x, Box::new(template(t, c, b, ys, ok)));
        }
        Shape::And(l, r) | Shape::Iff(l, r) | Shape::Or(l, r) => {
            let k = match sh { Shape::And(..) => 0, Shape::Iff(..) => 1, _ => 2 };
            return Tm::Two(k, Box::new(template(t, l, xs[0], ys, ok)), Box::new(template(t, r, xs[1], ys, ok)));
        }
        Shape::Not(l) => return Tm::Not(Box::new(template(t, l, xs[0], ys, ok))),
        Shape::Ex(b) => {
            spoil(t, xs[0], ys, ok);
            let x = local(t, xs[0]);
            let q = t.cx.beta(xs[1], &[x]);
            return Tm::Ex(x, Box::new(template(t, b, q, ys, ok)));
        }
        _ => {}
    }
    spoil(t, a, ys, ok);
    Tm::Fix(s)
}
fn plan(t: &mut Tr, c: Name, ls: Ls, twin: bool) -> Option<Rc<Plan>> {
    if let Some(p) = t.l.dec.elim.plans().get(&(c, ls, twin)) { return p.clone() }
    let (_, sig) = t.use_sig(c, ls);
    let ty = t.cx.const_type(c, ls);
    let n = if twin { env().binders(decl(c).ty).len() } else { sig.params.len() };
    let (ys, r) = t.cx.open_pis(ty, 1, n);
    let tys: Vec<E> = ys.iter().map(|&y| t.cx.local_type(y)).collect();
    let written = { let own = level::own_levels(&mut t.cx, c); let own = t.cx.levels(&own); let g = t.cx.const_type(c, own); t.cx.open_pis(g, 1, n).0 };
    let mut ok: Vec<Option<usize>> = (0..n).map(|i| match t.family(tys[i]) {
        Some((k, l)) if t.cx.is_zero(l) && (if twin { t.family(t.cx.local_type(written[i])).is_some_and(|f| t.cx.is_zero(f.1)) } else { sig.params[i].plain || matches!(sig.params[i].kind, PK::Type { el: true, .. }) && !sig.takes[i] }) => Some(k as usize),
        _ => None,
    }).collect();
    let p = loop {
        let before = ok.clone();
        let mut params = vec![];
        for i in 0..n {
            let s = if twin { t.cx.is_prop(tys[i]).then(|| t.shape_of(tys[i], Style::Native, false)) } else if let PK::Proof(s) = sig.params[i].kind { Some(s) } else { None };
            let dropped = twin && env().binders(decl(c).ty)[i].1 == Bi::Inst && s.is_none();
            params.push(match s { Some(s) => Some(template(t, s, tys[i], &ys, &mut ok)), None => { if !dropped { spoil(t, tys[i], &ys, &mut ok) } None } });
        }
        let s = if twin { t.shape_of(r, Style::Native, false) } else if let Res::Proof(s) = sig.res { s } else { break None };
        let res = template(t, s, r, &ys, &mut ok);
        if ok.iter().all(|k| k.is_none()) { break None }
        if ok == before { break Some(Rc::new(Plan { props: written.iter().map(|&x| t.family(t.cx.local_type(x)).is_some_and(|f| t.cx.is_zero(f.1))).collect(), arity: ok, params, res })) }
    };
    t.l.dec.elim.plans().insert((c, ls, twin), p.clone());
    p
}
type Vals = Vec<Option<(E, Sh)>>;
fn fit(t: &mut Tr, m: &Tm, p: E, s: Sh, bound: &mut Vec<(E, E)>, vals: &mut Vals, xs: &[E]) {
    if let Tm::Hole(k, args) = m {
        if vals[*k].is_some() { return }
        let Some(zs) = args.iter().map(|a| bound.iter().find(|b| b.0 == *a).map(|b| b.1)).collect::<Option<Vec<E>>>() else { return };
        if zs.windows(2).any(|w| t.cx.level(w[0]) >= t.cx.level(w[1])) || zs.iter().any(|&z| t.cx.tag(z) > proof_tag(EL)) { return }
        let v = lams(t, &zs, p);
        let others: Vec<E> = bound.iter().map(|b| b.1).collect();
        if !mentions(t, v, &others) && t.soft(v, xs[*k]) { vals[*k] = Some((v, s)) }
        return;
    }
    if s == EL { return }
    let (u, q) = t.not_as_pi(s, p);
    let q = if t.shape(u) == Shape::Rec { q } else { t.view(q) };
    let ys = t.cx.spine(q).1;
    match (m, t.shape(u)) {
        (Tm::Not(a), Shape::Pi(Some(d), _)) => { let Pi(x, _) = t.cx.n(q) else { return }; fit(t, a, x, d, bound, vals, xs) }
        (Tm::Pi(d, x, c), Shape::Pi(d2, c2)) => {
            let Pi(a, b) = t.cx.n(q) else { return };
            if let (Some(d), Some(d2)) = (d, d2) { fit(t, d, a, d2, bound, vals, xs) }
            let es: Vec<E> = bound.iter().map(|b| b.1).chain(xs.iter().copied()).chain([q]).collect();
            let y = t.fresh(q, a, d2.map_or(DATA, proof_tag), &es);
            let b = t.cx.inst(b, &[y]);
            bound.push((*x, y));
            fit(t, c, b, c2, bound, vals, xs);
            bound.pop();
        }
        (Tm::Two(0, a, b), Shape::And(l, r)) | (Tm::Two(1, a, b), Shape::Iff(l, r)) | (Tm::Two(2, a, b), Shape::Or(l, r)) => { fit(t, a, ys[0], l, bound, vals, xs); fit(t, b, ys[1], r, bound, vals, xs) }
        (Tm::Ex(x, b), Shape::Ex(c)) => {
            let es: Vec<E> = bound.iter().map(|b| b.1).chain(xs.iter().copied()).chain([q]).collect();
            let tag = t.first_tag(ys[0]);
            let y = t.fresh(ys[1], ys[0], tag, &es);
            let r = t.cx.beta(ys[1], &[y]);
            bound.push((*x, y));
            fit(t, b, r, c, bound, vals, xs);
            bound.pop();
        }
        _ => {}
    }
}
fn fill(t: &mut Tr, m: &Tm, vals: &Vals) -> Sh {
    let s = match m {
        Tm::Fix(s) => return *s,
        Tm::Hole(k, _) => return vals[*k].map_or(EL, |v| v.1),
        Tm::Pi(d, _, c) => { let d = d.as_ref().map(|d| fill(t, d, vals)); Shape::Pi(d, fill(t, c, vals)) }
        Tm::Two(k, a, b) => { let (a, b) = (fill(t, a, vals), fill(t, b, vals)); match k { 0 => Shape::And(a, b), 1 => Shape::Iff(a, b), _ => Shape::Or(a, b) } }
        Tm::Not(a) => Shape::Not(fill(t, a, vals)),
        Tm::Ex(_, b) => Shape::Ex(fill(t, b, vals)),
    };
    t.sh(s)
}
/// Its type is told by its head.
fn neutral(t: &mut Tr, e: E) -> bool {
    match t.cx.n(t.cx.head(e)) {
        Local(..) | Proj(..) => true,
        Const(c, ls) => {
            if !matches!(rule(c), None | Some(R::Twin(_) | R::Mk | R::Plain)) { return false }
            if decl(c).proj.is_some() { return true }
            let mut r = t.cx.const_type(c, ls);
            while let Pi(_, b) = t.cx.n(r) { r = b }
            !matches!(t.cx.n(t.cx.head(r)), Var(_))
        }
        _ => false,
    }
}
pub fn poly(t: &mut Tr, e: E, c: Name, ls: Ls, xs: &[E], r: Option<R>, goal: Option<(E, Sh)>) -> Option<(A, Sh, E)> {
    let twin = if let Some(R::Twin(i)) = r { Some(&TWINS[i]) } else { None };
    if decl(c).proj.is_some() { return None }
    let (u, sig) = t.use_sig(c, ls);
