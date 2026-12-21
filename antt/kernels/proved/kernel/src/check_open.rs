// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules of the formers that only the obligations of an open declaration write.
use crate::open_data::{draft, which};
use crate::prelude::*;
use crate::scope::*;
use crate::{check_cube, data, decl, level};

/// The levels of the text, and the open declaration that it names.
fn named(m: &mut M, g: &G, s: &Scope, t: T) -> (T, T) {
    (level::put_in(m, s.terms.lv, kid(t, 0)), draft(m, g, t))
}

/// Kid 1 of the text is a tuple of parameters.
fn parameters(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, lv: T, d: T) -> T {
    let ty = at_levels(m, lv, decl::param_type(d));
    checked(m, g, cx, s, kid(t, 1), ty)
}

/// Of a DATA1: PRE, or its UNIV once all constructors are there.
pub fn sort_of_data(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, d) = named(m, g, s, t);
    let p = parameters(m, g, cx, s, t, lv, d);
    let indices = data::at_one(m, lv, decl::index_type(d, which(t)), p);
    knot::check(m, g, cx, s, kid(t, 2), indices);
    if g.stage <= decl::nc(d) as u64 {
        return mk0(m, PRE, 0);
    }
    let k = at_levels(m, lv, kid(d, 1));
    let k = expose(m, k);
    assert!(tag(k) == UNIV && top(k) == 0);
    k
}

/// A chain of `n` CONS, of dimensions.
fn dimensions(m: &mut M, g: &G, cx: T, s: &mut Scope, mut l: T, mut n: usize) {
    while n > 0 {
        assert!(tag(l) == CONS);
        checked_as(m, g, cx, s, kid(l, 0), DIMT);
        l = kid(l, 1);
        n -= 1;
    }
    assert!(tag(l) == NIL)
