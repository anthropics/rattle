





















        (i, tele) = run_of_arguments(m, g, cx, s, t, i, e, text(pi));
        (i, ty) = run_of_arguments(m, g, cx, s, t, i, e, text(pi));
        agree(m, g, kid(all, i), ty, a, b);
        argument(m, g, cx, s, kid(t, i), &mut e, p);
        i += 1;
        i += 1;
        i += 1;
        kid(v, 0)
        knot::check(m, g, cx, s, t, ty)
        knot::check(m, g, kid(all, i), s, t, ty);
        later(m, &s.terms, a)
        let e = enter(m, pi);
        let e = enter(m, pi);
        let pi = expose(m, tele);
        let pi = headed(m, g, cx, ty, PI, EXPECTED_FUNCTION);
        next: above(top(v), types),
        none()
        p = kid(p, 1);
        return ty;
        terms: enter(m, v),
        ty
        types: enter(m, types),
        want(!is_none(v), UNBOUND_VARIABLE);
        want(former(pi) == PI, FIELD_MISMATCH);
        want(knot::conv(m, g, cx, ty, a, b), BOUNDARY_MISMATCH)
        want(knot::conv_ty(m, g, cx, a, b), BOUNDARY_MISMATCH)
        want(knot::conv_ty(m, g, cx, found, ty), refusal)
        want(tag(v) == FVAR, UNBOUND_VARIABLE);
    (i, rest)
    bind(&mut s.terms, v);
    bind(&mut s.types, ty)
    bind(e, v)
    check_soon(m, g, cx, s, a, dom);
    checked(m, g, cx, s, t, ty)
    cx: T,
    define(s, none(), x);
    form
    g: &G,
    if !same(found, ty) {
    if is_none(ty) {
    if tag(t) != BVAR || !same(type_of_index(s, aux(t) as usize), ty) {
    if tag(ty) == k || k >= BINDERS && former(ty) == k {
    if tag(ty) == PRE {
    k
    knot::check(m, g, cx, s, t, ty);
    later(m, &s.terms, kid(t, i))
    later(m, &s.terms, t)
    leave(m, e);
    leave(m, s.terms);
    leave(m, s.types)
    let all = cof::clauses(m, cx, phi);
    let all = cof::clauses(m, cx, phi);
    let dom = later(m, e, kid(p, 0));
    let form = knot::whnf(m, g, cx, ty);
    let k = knot::sort_of(m, g, cx, s, t);
    let mut i = 0;
    let mut i = 0;
    let rest = later(m, &e, p);
    let ty = lookup(&s.types, i);
    let ty = mk0(m, sort, 0);
    let v = if mask(kid(p, 1)) % 2 == 1 {
    let v = lookup(&s.terms, i);
    let x = fvar(m, above(above(above(s.next, cx), dom), other), dom);
    m: &mut M,
    mut e: Env,
    mut i: usize,
    mut p: T,
    pub next: u64,
    pub terms: Env,
    pub types: Env,
    s.next = above(above(s.next, ty), v);
    s.next = next
    s.terms.vals.pop();
    s.types.vals.pop();
    s: &mut Scope,
    Scope {
    t: T,
    tele
    ty
    want(tag(form) == k || k >= BINDERS && former(form) == k, refusal);
    want(tag(k) == UNIV, refusal);
    while i < len(all) {
    while i < len(all) {
    while i < len(t) && tag(p) == PI {
    while i < len(t) {
    while i < len(t) {
    x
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
    } else {
    } else {
    } else {
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
) -> (usize, T) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The checker's contexts, and premises under hypotheses.
/// `check`, with no call for a variable that has this very type.
/// `types` holds the type of each variable that a `let` binds; the value of any other is a free variable, which holds its own.
/// An argument for the Π that is written `p` in `e`. It is bound there, unless nothing names it.
/// Every name in the two is below `next`.
/// One more variable of the type `dom`, which is fresh for `other` too.
/// Takes the last variable away; `next` is as it was before that.
/// The head form of a type, which has to have this former.
/// The kids of `t` from `i` on are arguments for a function of the type `ty`; the answer is the type of the application.
/// The kids of `t` from `i` on are arguments for as many Π as are written at the head of `p` in `e`: where they end, and what is left.
/// The same where the Π are there with nothing computed, as in a telescope.
/// The scope of a value's text, where the closure `types` (or none) has the types.
/// The text has the type where φ holds.
/// The text has the type; the answer is its value.
/// The text is a dimension (DIMT), a cofibration (COFT), or a type or pretype (PRE); the answer is its value.
/// The text is a type; the answer is its UNIV.
/// The value of kid `i` of a text.
/// Two values are equal in `ty`, which may be PRE, where φ holds.
fn agree(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) {
fn argument(m: &mut M, g: &G, cx: T, s: &mut Scope, a: T, e: &mut Env, p: T) {
fn check_soon(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn agree_under(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) {
pub fn arguments(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mut i: usize, mut ty: T) -> T {
pub fn assume(m: &mut M, cx: T, s: &mut Scope, dom: T, other: T) -> T {
pub fn check_under(m: &mut M, g: &G, cx: T, s: &mut Scope, phi: T, t: T, ty: T) {
pub fn checked(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) -> T {
pub fn checked_as(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, sort: u8) -> T {
pub fn define(s: &mut Scope, ty: T, v: T) {
pub fn end_scope(m: &mut M, s: Scope) {
pub fn entries(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mut i: usize, mut tele: T) -> T {
pub fn forget(s: &mut Scope, next: u64) {
pub fn headed(m: &mut M, g: &G, cx: T, ty: T, k: u8, refusal: u8) -> T {
pub fn kan_type(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, refusal: u8) -> T {
pub fn run_of_arguments(
pub fn same_type(m: &mut M, g: &G, cx: T, found: T, ty: T, refusal: u8) {
pub fn scope_of(m: &mut M, v: T, types: T) -> Scope {
pub fn type_of_index(s: &Scope, i: usize) -> T {
pub fn val(m: &mut M, s: &Scope, t: T, i: usize) -> T {
pub struct Scope {
use crate::cof;
use crate::prelude::*;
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
