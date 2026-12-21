// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checker's contexts, and premises under hypotheses.
use crate::cof;
use crate::prelude::*;

/// `types` holds the type of each variable that a `let` binds; the value of any other is a free variable, which holds its own.
/// Every name in the two is below `next`.
pub struct Scope {
    pub terms: Env,
    pub types: Env,
    pub next: u64,
}

/// The scope of a value's text, where the closure `types` (or none) has the types.
pub fn scope_of(m: &mut M, v: T, types: T) -> Scope {
    Scope {
        terms: enter(m, v),
        types: enter(m, types),
        next: above(top(v), types),
    }
}

pub fn end_scope(m: &mut M, s: Scope) {
    leave(m, s.terms);
    leave(m, s.types)
}

#[inline(always)]
pub fn define(s: &mut Scope, ty: T, v: T) {
    s.next = above(above(s.next, ty), v);
    bind(&mut s.terms, v);
    bind(&mut s.types, ty)
}

/// One more variable of the type `dom`, which is fresh for `other` too.
pub fn assume(m: &mut M, cx: T, s: &mut Scope, dom: T, other: T) -> T {
    let x = fvar(m, above(above(above(s.next, cx), dom), other), dom);
    define(s, none(), x);
    x
}

/// Takes the last variable away; `next` is as it was before that.
#[inline(always)]
pub fn forget(s: &mut Scope, next: u64) {
    s.terms.vals.pop();
    s.types.vals.pop();
    s.next = next
}

#[inline(always)]
pub fn type_of_index(s: &Scope, i: usize) -> T {
    let v = lookup(&s.terms, i);
    let ty = lookup(&s.types, i);
    if is_none(ty) {
        want(tag(v) == FVAR, UNBOUND_VARIABLE);
        kid(v, 0)
    } else {
        want(!is_none(v), UNBOUND_VARIABLE);
        ty
    }
}

/// The value of kid `i` of a text.
#[inline(always)]
pub fn val(m: &mut M, s: &Scope, t: T, i: usize) -> T {
    later(m, &s.terms, kid(t, i))
}

/// The head form of a type, which has to have this former.
#[inline(always)]
pub fn headed(m: &mut M, g: &G, cx: T, ty: T, k: u8, refusal: u8) -> T {
    if tag(ty) == k || k >= BINDERS && former(ty) == k {
        return ty;
    }
    let form = knot::whnf(m, g, cx, ty);
    want(tag(form) == k || k >= BINDERS && former(form) == k, refusal);
    form
}

#[inline(always)]
pub fn same_type(m: &mut M, g: &G, cx: T, found: T, ty: T, refusal: u8) {
    if !same(found, ty) {
        want(knot::conv_ty(m, g, cx, found, ty), refusal)
    }
}

fn agree(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) {
    if tag(ty) == PRE {
        want(knot::conv_ty(m, g, cx, a, b), BOUNDARY_MISMATCH)
    } else {
        want(knot::conv(m, g, cx, ty, a, b), BOUNDARY_MISMATCH)
    }
}

/// Two values are equal in `ty`, which may be PRE, where φ holds.
pub fn agree_under(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) {
    let all = cof::clauses(m, cx, phi);
