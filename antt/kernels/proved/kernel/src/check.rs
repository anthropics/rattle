// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules: introductions are checked, eliminations inferred. A refusal does not return.
use crate::check_cube::*;
use crate::check_data::*;
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, data, globals, level, native};
use store::{get, put};

// Sorts. The sort of a type is its UNIV, and that of a pretype PRE.

/// A Π over what is no type, whose domain has been checked.
fn sort_of_product(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, dom: T) -> T {
    let (next, pre) = (s.next, mk0(m, PRE, 0));
    assume(m, cx, s, dom, dom);
    body(m, g, cx, s, dom, kid(t, 1), pre);
    forget(s, next);
    pre
}

/// A text under a variable of `dom`, which may be a hypothesis.
#[inline(always)]
fn body(m: &mut M, g: &G, cx: T, s: &mut Scope, dom: T, t: T, ty: T) {
    if former(dom) == PRF {
        let prf = expose(m, dom);
        assert!(tag(prf) == PRF);
        check_under(m, g, cx, s, kid(prf, 0), t, ty)
    } else {
        knot::check(m, g, cx, s, t, ty)
    }
}

/// The sort of a domain; SORT of 𝕀, 𝔽 and [φ].
fn sort_of_domain(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if tag(t) == PRF {
        checked_as(m, g, cx, s, kid(t, 0), COFT);
    } else if tag(t) != DIMT && tag(t) != COFT {
        return knot::sort_of(m, g, cx, s, t);
    }
    mk0(m, SORT, 0)
}

fn sort_of_pi(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let first = sort_of_domain(m, g, cx, s, kid(t, 0));
    let (next, dom) = (s.next, val(m, s, t, 0));
    if tag(first) != UNIV {
        return sort_of_product(m, g, cx, s, t, dom);
    }
    assume(m, cx, s, dom, dom);
    let rest = knot::sort_of(m, g, cx, s, kid(t, 1));
    forget(s, next);
    if tag(rest) == UNIV {
        level::max(m, first, rest)
    } else {
        rest
    }
}

/// The telescope has `n` entries, which are types; the answer is the least UNIV of them all.
fn telescope(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, n: usize) -> T {
    advice::stack(&m.adv);
    if n == 0 {
        assert!(tag(t) == NIL);
        return level::zero(m);
    }
    assert!(tag(t) == PI);
    let first = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
    let (next, dom) = (s.next, val(m, s, t, 0));
    assume(m, cx, s, dom, dom);
    let rest = telescope(m, g, cx, s, kid(t, 1), n - 1);
    forget(s, next);
    level::max(m, first, rest)
}

/// The labels differ: advice gives the place of each in their order, and a label is found again at its place.
pub fn distinct(labels: T) {
    let order = advice::check::order(labels);
    assert!(order.len() == len(labels));
    let mut i = 0;
    while i < len(labels) {
        assert!(order[i] < len(labels));
        if i > 0 {
            want(
                aux(kid(labels, order[i - 1])) < aux(kid(labels, order[i])),
                INVALID_RECORD_TYPE,
            )
        }
        i += 1;
    }
}

fn sort_of_term(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, t);
    let k = headed(m, g, cx, ty, UNIV, EXPECTED_TYPE);
    assert!(top(k) == 0);
    k
}

fn sort_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
        PI => sort_of_pi(m, g, cx, s, t),
        SUB => sort_of_sub(m, g, cx, s, t),
        SPLIT => sort_of_split(m, g, cx, s, t),
        DATA1 => crate::check_open::sort_of_data(m, g, cx, s, t),
        _ => no!(EXPECTED_TYPE),
    }
}

// Inference.

/// The levels of a constant, and its type as a text under them.
#[inline(always)]
fn declared(m: &mut M, g: &G, s: &Scope, c: T) -> (T, T) {
    assert!(!is_none(kid(c, 0)));
    (
        level::put_in(m, s.terms.lv, kid(c, 0)),
        globals::type_text(m, g, c),
    )
}

#[inline(never)]
fn constant(m: &mut M, g: &G, s: &Scope, t: T) -> T {
    let (lv, ty) = declared(m, g, s, t);
    at_levels(m, lv, ty)
}

/// An application of a constant, whose type is read where it stands.
fn infer_call(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, ty) = declared(m, g, s, kid(t, 0));
    let e = empty(m, lv);
    let (i, rest) = run_of_arguments(m, g, cx, s, t, 1, e, ty);
    arguments(m, g, cx, s, t, i, rest)
}

#[inline(never)]
fn infer_app(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if advice::check::is_constant(kid(t, 0)) {
        return infer_call(m, g, cx, s, t);
    }
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    arguments(m, g, cx, s, t, 1, ty)
}

#[inline(never)]
fn infer_proj(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let (ty, r) = (knot::whnf(m, g, cx, ty), val(m, s, t, 0));
    let field = data::field_type(m, g, cx, ty, r, aux(t));
    want(!is_none(field), EXPECTED_RECORD);
    field
}

/// Of [type, term, …].
#[inline(never)]
fn infer_the(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = checked_as(m, g, cx, s, kid(t, 0), PRE);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    ty
}

fn infer_univ(m: &mut M, s: &Scope, t: T) -> T {
    let u = later(m, &s.terms, t);
    let u = expose(m, u);
    assert!(tag(u) == UNIV);
    level::succ(m, u)
}

fn infer_literal(m: &mut M, g: &G, cx: T, s: &Scope, t: T) -> T {
    let v = later(m, &s.terms, t);
    let v = expose(m, v);
    native::infer(m, g, cx, v)
}

/// Both kids are dimensions, or both cofibrations.
fn infer_cof(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, sort: u8) -> T {
    let ty = mk0(m, sort, 0);
    knot::check(m, g, cx, s, kid(t, 0), ty);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    mk0(m, COFT, 0)
}

fn infer_rec_ty(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    distinct(kid(t, 0));
    telescope(m, g, cx, s, kid(t, 1), len(kid(t, 0)))
}

#[inline(never)]
fn infer_rare(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
