











        !data::is_open(g, aux(x) / PAIR) && decl::ni(d, (aux(x) % PAIR) as usize) != 0,
        _ => no!(CANNOT_INFER),
        at_levels(m, kid(v, 0), decl::param_type(d)),
        aux(x) == aux(y) && level::equal(kid(x, 0), kid(y, 0)),
        decl::index_type(d, (aux(v) % PAIR) as usize),
        EXPECTED_DATA_TYPE,
        EXPECTED_DATA_TYPE,
        EXPECTED_DATA_TYPE,
        EXPECTED_DATA_TYPE,
        FCOE => crate::check_open::infer_fcoe(m, g, cx, s, t),
        FHCOM => crate::check_open::infer_fhcom(m, g, cx, s, t),
        i += 1;
        kid(v, 0),
        LCOE => infer_lcoe(m, g, cx, s, t),
        len(form) == 1 + decl::np(d) + decl::ni(d, (aux(x) % PAIR) as usize),
        m,
        mk0(m, DIMT, 0),
        p,
        PCON1 => crate::check_open::infer_path(m, g, cx, s, t),
        tag(form) == APP && tag(kid(form, 0)) == DATA,
        TCOE => infer_tcoe(m, g, cx, s, t),
    (x, finish(m, TUPLE, 0, ps))
    );
    );
    );
    );
    );
    );
    assert!(len(t) == 1 + len(kid(t, 0)));
    assert!(tag(v) == TCOE);
    checked_as(m, g, cx, s, kid(t, 2), DIMT);
    d
    data::record_type(m, g, cx, form)
    entries(m, g, cx, s, t, 0, kid(rt, 0));
    entries(m, g, cx, s, t, 1, kid(rt, 1));
    i == len(a)
    kan::type_of(m, g, v)
    knot::check(m, g, cx, s, kid(t, 5), start);
    let (dim, params) = (
    let (dim, zero) = (mk0(m, DIMT, 0), mk0(m, I0, 0));
    let (x, p) = sort_at(m, g, cx, line, z);
    let (y, q) = sort_at(m, g, cx, line, zero);
    let d = data::declaration_of(m, g, x);
    let d = indexed(m, g, v);
    let d = indexed(m, g, x);
    let d = indexed(m, g, x);
    let delta = checked(m, g, cx, s, kid(t, 4), indices);
    let form = knot::whnf(m, g, cx, ty);
    let form = knot::whnf(m, g, cx, ty);
    let form = knot::whnf(m, g, cx, ty);
    let indices = data::at_one(
    let line = checked(m, g, cx, s, kid(t, 3), lines);
    let line = val(m, s, t, 2);
    let lines = mk2(m, PI, 0, dim, params);
    let mut i = 0;
    let mut ps = buffer(m);
    let p = app(m, line, r);
    let r = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    let rt = headed(m, g, cx, ty, TUPLETY, EXPECTED_RECORD);
    let rt = record_form(m, g, cx, ty);
    let start = mk3(m, DATA1, aux(v), kid(v, 0), p, delta);
    let target = entries(m, g, cx, s, t, 0, tele);
    let tele = data::con_type(m, g, form, aux(t));
    let ty = app(m, line, r);
    let ty = at_levels(m, kid(x, 0), decl::param_type(d));
    let ty = check_cube::infer_coe(m, g, cx, s, t);
    let v = layer(m, &s.terms, t);
    let x = kid(form, 0);
    let z = fvar(m, above(above(top(cx), line), q), dim);
    line_of_indices(m, g, cx, line);
    match tag(t) {
    push_kids(&mut ps, form, 1, 1 + decl::np(d));
    same_type(m, g, cx, target, form, INDEX_MISMATCH)
    ty
    want(
    want(
    want(
    want(
    want(!is_none(tele), EXPECTED_DATA_TYPE);
    want(aux(rt) == len(t) as u64, INDEX_MISMATCH);
    want(knot::conv(m, g, cx, ty, p, q), TYPE_MISMATCH)
    want(len(kid(t, 0)) == len(kid(rt, 0)), FIELD_MISMATCH);
    want(len(t) == data::con_fields(m, g, aux(t)), CONSTRUCTOR_ARITY);
    want(same_labels(kid(t, 0), kid(rt, 0)), FIELD_MISMATCH);
    want(tag(rt) == RECTY, EXPECTED_RECORD);
    while i < len(a) && aux(kid(a, i)) == aux(kid(b, i)) {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The typing rules of records, point constructors and the two formal coercions.
/// The declaration of a DATA or TCOE, whose sort has indices.
/// The line at a dimension is a sort that has indices, at all its arguments: the DATA, and the tuple of its parameters.
/// The parameters do not move along the line.
fn indexed(m: &mut M, g: &G, x: T) -> T {
fn infer_lcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn infer_tcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn line_of_indices(m: &mut M, g: &G, cx: T, line: T) {
fn record_form(m: &mut M, g: &G, cx: T, ty: T) -> T {
fn same_labels(a: T, b: T) -> bool {
fn sort_at(m: &mut M, g: &G, cx: T, line: T, r: T) -> (T, T) {
pub fn check_con(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_rec(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_tuple(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn infer_data(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
use crate::prelude::*;
use crate::scope::*;
use crate::{check_cube, data, decl, kan, level};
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
