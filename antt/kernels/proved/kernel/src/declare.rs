// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing of declarations: S1 to S5 over the table, and the faces with the declaration open.
use crate::open_text::{shift, tuple, tuple_type};
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, decl, level};

/// The text names nothing but the `n` variables in scope.
fn within(n: usize, t: T) {
    want(loose(t) <= n, UNBOUND_VARIABLE)
}

/// The text is a type, which fits in the universe `bound` if that is not none.
fn fitting(m: &mut M, g: &G, cx: T, s: &mut Scope, n: usize, t: T, bound: T) {
    within(n, t);
    let k = kan_type(m, g, cx, s, t, EXPECTED_TYPE);
    if !is_none(bound) {
        let most = level::normal(m, none(), kid(kid(bound, 0), 0));
        want(level::at_most(kid(kid(k, 0), 0), most), INVALID_SIGNATURE)
    }
}

/// So is each entry, which is then assumed.
fn telescope(m: &mut M, g: &G, cx: T, s: &mut Scope, n: usize, tele: T, bound: T) {
    let mut i = 0;
    while i < len(tele) {
        fitting(m, g, cx, s, n + i, kid(tele, i), bound);
        let a = val(m, s, tele, i);
        assume(m, cx, s, a, a);
        i += 1;
    }
}

fn parameters(m: &mut M, g: &G, cx: T, d: T) -> Scope {
    let mut s = scope_of(m, none(), none());
    telescope(m, g, cx, &mut s, 0, kid(d, 2), none());
    s
}

fn sorts(m: &mut M, g: &G, cx: T, d: T) {
    let mut k = 0;
    while k < decl::ns(d) {
        let mut s = parameters(m, g, cx, d);
        telescope(m, g, cx, &mut s, decl::np(d), kid(kid(d, 3), k), kid(d, 1));
        end_scope(m, s);
        k += 1;
    }
}

/// Under the parameters, `tele` is a telescope in the declaration's universe, and under it stand indices of the sort `k`.
fn family(m: &mut M, g: &G, cx: T, d: T, tele: T, k: usize, indices: T) {
    let mut s = parameters(m, g, cx, d);
    telescope(m, g, cx, &mut s, decl::np(d), tele, kid(d, 1));
    let (ty, by) = (tuple_type(m, kid(kid(d, 3), k)), shift(m, len(tele)));
    let (ty, t) = (knot::subst(m, none(), ty, by), tuple(m, indices));
    within(decl::np(d) + len(tele), ty);
    within(decl::np(d) + len(tele), t);
    let ty = later(m, &s.terms, ty);
    knot::check(m, g, cx, &mut s, t, ty);
    end_scope(m, s)
}

/// The external fields before field `n`, then `more`.
fn externals(m: &mut M, c: T, n: usize, more: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < n {
        if aux(decl::field(c, j)) == 0 {
            out.push(kid(decl::field(c, j), 0));
        }
        j += 1;
    }
    push_kids(&mut out, more, 0, len(more));
    finish(m, LIST, 0, out)
