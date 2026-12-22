









        && same_parts(m, g, cx, d, a, b, decl::fields_type(decl::con(d, which(a))))
        i += 1;
        l = expose(m, kid(l, 1));
        out.push(kid(l, 0));
        return false;
        return false;
        return false;
        return none();
        return none();
    (aux(v) % PAIR) as usize
    assert!(len(rs) == decl::dims(c) && len(rs) != 0);
    assert!(tag(l) == NIL);
    assert!(tag(t) == TUPLE && len(t) == n);
    data::at_kids(m, kid(v, 0), decl::boundary(c), all, 0, len(all))
    data::declaration_of(m, g, v)
    finish(m, LIST, 0, out)
    i == len(a) && i == len(b)
    if !cof::holds(m, cx, phi) {
    if !data::is_open(g, aux(v) / PAIR) {
    if !knot::conv(m, g, cx, params, kid(a, 1), kid(b, 1)) {
    if aux(a) != aux(b) || !level::equal(kid(a, 0), kid(b, 0)) {
    if aux(a) != aux(b) || !level::equal(kid(a, 0), kid(b, 0)) {
    knot::conv(m, g, cx, ty, kid(a, 2), kid(b, 2))
    let (c, rs) = (decl::con(d, which(v)), entries(m, kid(v, 3)));
    let (rs, ss) = (entries(m, kid(a, 3)), entries(m, kid(b, 3)));
    let all = finish(m, LIST, 0, all);
    let d = data::declaration_of(m, g, a);
    let d = data::declaration_of(m, g, a);
    let d = data::declaration_of(m, g, v);
    let mut all = buffer(m);
    let mut i = 0;
    let mut l = expose(m, v);
    let mut out = buffer(m);
    let params = at_levels(m, kid(a, 0), decl::param_type(d));
    let phi = data::at_kids(m, kid(v, 0), decl::face(c), rs, 0, len(rs));
    let t = expose(m, v);
    let ty = data::at_one(m, kid(a, 0), next, kid(a, 1));
    push_kids(&mut all, rs, 0, len(rs));
    push_kids(out, t, 0, n)
    push_tuple(m, &mut all, kid(v, 1), decl::np(d));
    push_tuple(m, &mut all, kid(v, 2), decl::nf(c));
    same_dims(cx, rs, ss)
    same_parts(m, g, cx, d, a, b, decl::index_type(d, which(a)))
    want(data::is_open(g, aux(v) / PAIR), CANNOT_INFER);
    while i < len(a) && cof::same_dim(cx, kid(a, i), kid(b, i)) {
    while tag(l) == CONS {
    }
    }
    }
    }
    }
    }
    }
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An open declaration has no constants, so its sorts and path constructors stay DATA1 and PCON1: their boundary and congruence.
/// Appends the `n` entries of a TUPLE.
/// The boundary of a PCON1 whose face holds; else none.
/// The declaration of a DATA1, PCON1 or FCOE, which is the open one.
/// The entries of a chain of CONS.
/// The parameters are equal, and so are the next kids, whose type is written under the parameters.
/// Two DATA1.
/// Two PCON1.
fn entries(m: &mut M, v: T) -> T {
fn push_tuple(m: &mut M, out: &mut Vec<T>, v: T, n: usize) {
fn same_dims(cx: T, a: T, b: T) -> bool {
fn same_parts(m: &mut M, g: &G, cx: T, d: T, a: T, b: T, next: T) -> bool {
pub fn draft(m: &mut M, g: &G, v: T) -> T {
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn same_path(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn same_sort(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn which(v: T) -> usize {
use crate::prelude::*;
use crate::{cof, data, decl, level};
}
}
}
}
}
}
}
}
}
