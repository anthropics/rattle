







































                aux(kid(labels, order[i - 1])) < aux(kid(labels, order[i])),
                INVALID_RECORD_TYPE,
            )
            want(
        _ => infer_data(m, g, cx, s, t),
        _ => infer_rare(m, g, cx, s, t),
        _ => no!(COFIBRATION_NOT_ENTAILED),
        _ => no!(EXPECTED_TYPE),
        APP | CASES => infer_app(m, g, cx, s, t),
        assert!(!is_none(ty) && tag(ty) != SORT);
        assert!(order[i] < len(labels));
        assert!(tag(prf) == PRF);
        assert!(tag(t) == NIL);
        BOX => check_box(m, g, cx, s, t, ty),
        CAND | COR => infer_cof(m, g, cx, s, t, COFT),
        CAP => infer_cap(m, g, cx, s, t),
        CEQ => infer_cof(m, g, cx, s, t, DIMT),
        check_rule(m, g, cx, s, t, mode);
        check_under(m, g, cx, s, kid(prf, 0), t, ty)
        checked_as(m, g, cx, s, kid(t, 0), COFT);
        COE => infer_coe(m, g, cx, s, t),
        CON => check_con(m, g, cx, s, t, ty),
        DATA1 => crate::check_open::sort_of_data(m, g, cx, s, t),
        DEF | RECORD | DATA | PATHCON | ELIM => constant(m, g, s, t),
        EAPP => infer_eapp(m, g, cx, s, t),
        ELAM => check_elam(m, g, cx, s, t, ty),
        EXT => infer_ext(m, g, cx, s, t),
        globals::type_text(m, g, c),
        HCOM => infer_hcom(m, g, cx, s, t),
        i += 1;
        I0 | I1 => mk0(m, DIMT, 0),
        if i > 0 {
        infer_node(m, g, cx, s, t)
        infer_rule(m, g, cx, s, t)
        INS => check_in_s(m, g, cx, s, t, ty),
        judge_let(m, g, cx, s, t, mode)
        knot::check(m, g, cx, s, kid(t, 2), mode);
        knot::check(m, g, cx, s, t, ty)
        knot::infer(m, g, cx, s, kid(t, 2))
        knot::sort_of(m, g, cx, s, kid(t, 2))
        LAM => check_lam(m, g, cx, s, t, 0, ty),
        LAMP => check_lam(m, g, cx, s, t, 1, ty),
        let found = infer(m, g, cx, s, t);
        let mode = mk0(m, SORT, 0);
        let prf = expose(m, dom);
        level::max(m, first, rest)
        level::put_in(m, s.terms.lv, kid(c, 0)),
        mode
        mode
        NAT | BIG | CHAR | STR => infer_literal(m, g, cx, s, t),
        once(m, g, cx, s, t, mode)
        once(m, g, cx, s, t, ty);
        OUTS => infer_out_s(m, g, cx, s, t),
        PI => kan_type(m, g, cx, s, t, TYPE_MISMATCH),
        PI => sort_of_pi(m, g, cx, s, t),
        PROJ => infer_proj(m, g, cx, s, t),
        REC => check_rec(m, g, cx, s, t, ty),
        RECTY => infer_rec_ty(m, g, cx, s, t),
        remembered(m, g, cx, s, t, mode)
        rest
        return infer_call(m, g, cx, s, t);
        return knot::sort_of(m, g, cx, s, t);
        return known;
        return level::zero(m);
        return sort_of_product(m, g, cx, s, t, dom);
        rule(m, g, cx, s, t, mode)
        same_type(m, g, cx, found, ty, TYPE_MISMATCH)
        sort_of(m, g, cx, s, t);
        sort_of_term(m, g, cx, s, t)
        sort_rule(m, g, cx, s, t)
        SPLIT => check_system(m, g, cx, s, t, ty),
        SPLIT => sort_of_split(m, g, cx, s, t),
        STAR => check_star(m, g, cx, ty),
        SUB => sort_of_sub(m, g, cx, s, t),
        THE => infer_the(m, g, cx, s, t),
        TOP | BOT | SYM => mk0(m, COFT, 0),
        TUPLE => check_tuple(m, g, cx, s, t, ty),
        type_of_index(s, aux(t) as usize)
        UNIV => infer_univ(m, s, t),
        VIN => check_vin(m, g, cx, s, t, ty),
        VPROJ => infer_vproj(m, g, cx, s, t),
        VTY => infer_v(m, g, cx, s, t),
        written_face(m, g, cx, s, t, dom)
        }
    (
    )
    advice::check::binder_fits(t, former(dom));
    advice::stack(&m.adv);
    answer
    answer
    arguments(m, g, cx, s, t, 1, ty)
    arguments(m, g, cx, s, t, i, rest)
    assert!(!is_none(kid(c, 0)));
    assert!(order.len() == len(labels));
    assert!(tag(t) == PI);
    assert!(tag(u) == UNIV);
    assert!(top(k) == 0);
    assume(m, cx, s, dom, dom);
    assume(m, cx, s, dom, dom);
    assume(m, cx, s, dom, dom);
    at_levels(m, lv, ty)
    body(m, g, cx, s, dom, kid(t, 1), pre);
    body(m, g, cx, s, dom, kid(t, at), cod);
    check(m, g, cx, &mut s, t, ty);
    define(s, ty, v);
    distinct(kid(t, 0));
    element(m, g, cx, ty, t)
    end_scope(m, own);
    end_scope(m, s)
    end_scope(m, s);
    field
    forget(s, next)
    forget(s, next);
    forget(s, next);
    forget(s, next);
    forget(s, next);
    if !is_none(known) {
    if advice::check::is_constant(kid(t, 0)) {
    if advice::check::is_form(t) {
    if advice::check::worth(&mut m.adv, t) {
    if at == 1 {
    if former(dom) == PRF {
    if n == 0 {
    if tag(first) != UNIV {
    if tag(rest) == UNIV {
    if tag(t) == BVAR {
    if tag(t) == LET {
    if tag(t) == PRF {
    if tag(ty) == PRE {
    is_type(m, g, cx, ty);
    k
    k
    knot::check(m, g, cx, s, kid(t, 0), ty);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    let (i, rest) = run_of_arguments(m, g, cx, s, t, 1, e, ty);
    let (lv, ty) = declared(m, g, s, kid(t, 0));
    let (lv, ty) = declared(m, g, s, t);
    let (next, dom) = (s.next, part(m, pi, 0));
    let (next, dom) = (s.next, val(m, s, t, 0));
    let (next, dom) = (s.next, val(m, s, t, 0));
    let (next, pre) = (s.next, mk0(m, PRE, 0));
    let (next, v) = (s.next, val(m, s, t, 1));
    let (phi, prf) = (checked_as(m, g, cx, s, kid(t, 0), COFT), expose(m, dom));
    let (ty, r) = (knot::whnf(m, g, cx, ty), val(m, s, t, 0));
    let (v, types) = (close(m, &s.terms, t), close(m, &s.types, t));
    let answer = if is_none(mode) {
    let answer = rule(m, g, cx, &mut own, text(v), mode);
    let cod = inst(m, pi, 1, x);
    let cx = cof::narrow(cx, marks(v) | marks(types) | marks(mode));
    let e = empty(m, lv);
    let field = data::field_type(m, g, cx, ty, r, aux(t));
    let first = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
    let first = sort_of_domain(m, g, cx, s, kid(t, 0));
    let k = headed(m, g, cx, ty, UNIV, EXPECTED_TYPE);
    let k = sort_of(m, g, cx, &mut s, ty);
    let known = get(&m.memo, MEMO_CHECK, cx, v, types, mode);
    let mut i = 0;
    let mut own = scope_of(m, v, types);
    let mut s = scope_of(m, none(), none());
    let mut s = scope_of(m, none(), none());
    let order = advice::check::order(labels);
    let pi = headed(m, g, cx, ty, PI, EXPECTED_FUNCTION);
    let prf = expose(m, ty);
    let rest = knot::sort_of(m, g, cx, s, kid(t, 1));
    let rest = telescope(m, g, cx, s, kid(t, 1), n - 1);
    let ty = checked_as(m, g, cx, s, kid(t, 0), PRE);
    let ty = infer_the(m, g, cx, s, t);
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let ty = knot::infer(m, g, cx, s, t);
    let ty = later(m, &s.terms, ty);
    let ty = mk0(m, sort, 0);
    let u = expose(m, u);
    let u = later(m, &s.terms, t);
    let v = expose(m, v);
    let v = later(m, &s.terms, t);
    let x = assume(m, cx, s, dom, pi);
    level::max(m, first, rest)
    level::succ(m, u)
    match tag(t) {
    match tag(t) {
    match tag(t) {
    match tag(t) {
    mk0(m, COFT, 0)
    mk0(m, SORT, 0)
    native::infer(m, g, cx, v)
    once(m, g, cx, s, t, none())
    pre
    put(&mut m.memo, MEMO_CHECK, cx, v, types, mode, answer);
    telescope(m, g, cx, s, kid(t, 1), len(kid(t, 0)))
    ty
    want(!is_none(field), EXPECTED_RECORD);
    want(cof::equivalent(m, cx, phi, kid(prf, 0)), TYPE_MISMATCH)
    want(cof::holds(m, cx, kid(prf, 0)), COFIBRATION_NOT_ENTAILED)
    want(tag(prf) == PRF, CANNOT_INFER);
    while i < len(labels) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if advice::check::is_checked(t, ty) {
    } else if is_none(mode) {
    } else if tag(mode) == SORT {
    } else if tag(mode) == SORT {
    } else if tag(t) != DIMT && tag(t) != COFT {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    };
#[expect(unused_variables)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
// Checking.
// Copyright 2026 Anthropic PBC
// Inference.
// Sorts. The sort of a type is its UNIV, and that of a pretype PRE.
// SPDX-License-Identifier: Apache-2.0
// The three judgments. A mode is none (infer), SORT (find the sort), or the type that is asked; the answer is the type or sort.
//! The typing rules: introductions are checked, eliminations inferred. A refusal does not return.
/// `ty` is a type or pretype, and `t` an element.
/// `ty` may be PRE.
/// A LAM or a LAMP, whose body is kid `at`.
/// A text under a variable of `dom`, which may be a hypothesis.
/// A Π over what is no type, whose domain has been checked.
/// An application of a constant, whose type is read where it stands.
/// Both kids are dimensions, or both cofibrations.
/// Of [type, term, …].
/// The closed text `t` is an element of the closed text `ty`, which is known to be a type or pretype.
/// The closed text `ty` is a type (the answer is its UNIV) or a pretype (PRE).
/// The judgment in the scope of just the variables that the text names, where its answer is kept.
/// The labels differ: advice gives the place of each in their order, and a label is found again at its place.
/// The levels of a constant, and its type as a text under them.
/// The sort of a domain; SORT of 𝕀, 𝔽 and [φ].
/// The telescope has `n` entries, which are types; the answer is the least UNIV of them all.
/// The φ of `λ[φ].` is the one that its type asks for.
fn body(m: &mut M, g: &G, cx: T, s: &mut Scope, dom: T, t: T, ty: T) {
fn check_lam(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, at: usize, ty: T) {
fn check_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
fn check_star(m: &mut M, g: &G, cx: T, ty: T) {
fn constant(m: &mut M, g: &G, s: &Scope, t: T) -> T {
fn declared(m: &mut M, g: &G, s: &Scope, c: T) -> (T, T) {
fn infer_app(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_call(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_cof(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, sort: u8) -> T {
fn infer_literal(m: &mut M, g: &G, cx: T, s: &Scope, t: T) -> T {
fn infer_node(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_proj(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_rare(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_rec_ty(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_the(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_univ(m: &mut M, s: &Scope, t: T) -> T {
fn judge_let(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
fn once(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
fn remembered(m: &mut M, g: &G, cx: T, s: &Scope, t: T, mode: T) -> T {
fn rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
fn sort_of_domain(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn sort_of_pi(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn sort_of_product(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, dom: T) -> T {
fn sort_of_term(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn sort_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn telescope(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, n: usize) -> T {
fn written_face(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, dom: T) {
pub fn check(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn definition(m: &mut M, g: &G, cx: T, ty: T, t: T) {
pub fn distinct(labels: T) {
pub fn element(m: &mut M, g: &G, cx: T, ty: T, t: T) {
pub fn infer(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn is_type(m: &mut M, g: &G, cx: T, ty: T) -> T {
pub fn sort_of(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
use crate::check_cube::*;
use crate::check_data::*;
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, data, globals, level, native};
use store::{get, put};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
