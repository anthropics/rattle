







        assert!(tag(l) == CONS);
        checked_as(m, g, cx, s, kid(l, 0), DIMT);
        checked_as(m, g, cx, s, kid(t, 2), DIMT),
        checked_as(m, g, cx, s, kid(t, 3), DIMT),
        data::at_one(m, lv, decl::index_type(d, which(t)), p),
        l = kid(l, 1);
        mk0(m, DIMT, 0),
        n -= 1;
        return mk0(m, PRE, 0);
    (level::put_in(m, s.terms.lv, kid(t, 0)), draft(m, g, t))
    );
    );
    a
    assert!(!decl::is_plain(d));
    assert!(aux(t) % PAIR < g.stage && decl::dims(c) != 0 && aux(c) < PAIR);
    assert!(decl::ni(d, which(t)) != 0);
    assert!(tag(k) == UNIV && top(k) == 0);
    assert!(tag(kid(t, 2)) == DATA1);
    assert!(tag(l) == NIL)
    check_cube::tube(m, g, cx, s, t, a, cap);
    checked(m, g, cx, s, kid(t, 1), ty)
    dimensions(m, g, cx, s, kid(t, 3), decl::dims(c));
    if g.stage <= decl::nc(d) as u64 {
    k
    knot::check(m, g, cx, s, kid(t, 2), indices);
    knot::check(m, g, cx, s, kid(t, 5), start);
    let (_, d) = named(m, g, s, kid(t, 2));
    let (dim, indices) = (
    let (first, last) = (app(m, line, from), app(m, line, to));
    let (from, to) = (
    let (lv, d) = named(m, g, s, t);
    let (lv, d) = named(m, g, s, t);
    let (lv, d) = named(m, g, s, t);
    let a = checked_as(m, g, cx, s, kid(t, 2), PRE);
    let both = mk2(m, LIST, 0, p, x);
    let c = decl::con(d, which(t));
    let cap = checked(m, g, cx, s, kid(t, 5), a);
    let fields = data::at_one(m, lv, decl::fields_type(c), p);
    let indices = data::at_one(m, lv, decl::index_type(d, which(t)), p);
    let k = at_levels(m, lv, kid(d, 1));
    let k = expose(m, k);
    let line = checked(m, g, cx, s, kid(t, 4), lines);
    let lines = mk2(m, PI, 0, dim, indices);
    let p = parameters(m, g, cx, s, t, lv, d);
    let p = parameters(m, g, cx, s, t, lv, d);
    let p = parameters(m, g, cx, s, t, lv, d);
    let start = mk3(m, DATA1, aux(t), lv, p, first);
    let target = data::at_kids(m, lv, decl::target(c), both, 0, 2);
    let ty = at_levels(m, lv, decl::param_type(d));
    let x = checked(m, g, cx, s, kid(t, 2), fields);
    mk3(m, DATA1, aux(t) / PAIR * PAIR + aux(c), lv, p, target)
    mk3(m, DATA1, aux(t), lv, p, last)
    while n > 0 {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The typing rules of the formers that only the obligations of an open declaration write.
/// A chain of `n` CONS, of dimensions.
/// Kid 1 of the text is a tuple of parameters.
/// Of a DATA1: PRE, or its UNIV once all constructors are there.
/// The levels of the text, and the open declaration that it names.
fn dimensions(m: &mut M, g: &G, cx: T, s: &mut Scope, mut l: T, mut n: usize) {
fn named(m: &mut M, g: &G, s: &Scope, t: T) -> (T, T) {
fn parameters(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, lv: T, d: T) -> T {
pub fn infer_fcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_fhcom(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_path(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn sort_of_data(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
use crate::open_data::{draft, which};
use crate::prelude::*;
use crate::scope::*;
use crate::{check_cube, data, decl, level};
}
}
}
}
}
}
}
