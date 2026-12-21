// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An open declaration has no constants, so its sorts and path constructors stay DATA1 and PCON1: their boundary and congruence.
use crate::prelude::*;
use crate::{cof, data, decl, level};

/// The declaration of a DATA1, PCON1 or FCOE, which is the open one.
pub fn draft(m: &mut M, g: &G, v: T) -> T {
    want(data::is_open(g, aux(v) / PAIR), CANNOT_INFER);
    data::declaration_of(m, g, v)
}

#[inline(always)]
pub fn which(v: T) -> usize {
    (aux(v) % PAIR) as usize
}

/// Appends the `n` entries of a TUPLE.
fn push_tuple(m: &mut M, out: &mut Vec<T>, v: T, n: usize) {
    let t = expose(m, v);
    assert!(tag(t) == TUPLE && len(t) == n);
    push_kids(out, t, 0, n)
}

/// The entries of a chain of CONS.
fn entries(m: &mut M, v: T) -> T {
    let mut out = buffer(m);
    let mut l = expose(m, v);
    while tag(l) == CONS {
        out.push(kid(l, 0));
        l = expose(m, kid(l, 1));
    }
    assert!(tag(l) == NIL);
    finish(m, LIST, 0, out)
}

/// The boundary of a PCON1 whose face holds; else none.
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    if !data::is_open(g, aux(v) / PAIR) {
        return none();
    }
    let d = data::declaration_of(m, g, v);
    let (c, rs) = (decl::con(d, which(v)), entries(m, kid(v, 3)));
    assert!(len(rs) == decl::dims(c) && len(rs) != 0);
    let phi = data::at_kids(m, kid(v, 0), decl::face(c), rs, 0, len(rs));
    if !cof::holds(m, cx, phi) {
