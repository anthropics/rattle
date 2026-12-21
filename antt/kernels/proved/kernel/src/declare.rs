













            any = true;
            at_stage(m, g, d, k, decl::obligation(decl::con(d, k)));
            family(m, g, cx, d, tele, aux(f) as usize - 1, kid(f, 1));
            let tele = externals(m, c, j, kid(f, 0));
            out.push(kid(decl::field(c, j), 0));
        &mut s,
        assume(m, cx, s, a, a);
        at_stage(m, g, d, decl::nc(d) + 1, decl::methods_obligation(d))
        cx,
        decl::np(r),
        decl::record_fields(r),
        end_scope(m, s);
        family(m, g, cx, d, tele, decl::sort(c), kid(c, 1));
        fitting(m, g, cx, s, n + i, kid(tele, i), bound);
        g,
        i += 1;
        if aux(decl::field(c, j)) == 0 {
        if aux(f) != 0 && !decl::is_simple(f) {
        if tag(decl::face(decl::con(d, k))) != BOT {
        j += 1;
        j += 1;
        k += 1;
        k += 1;
        k += 1;
        kid(r, 1),
        let a = val(m, s, tele, i);
        let c = decl::con(d, k);
        let f = decl::field(c, j);
        let most = level::normal(m, none(), kid(kid(bound, 0), 0));
        let mut s = parameters(m, g, cx, d);
        let tele = externals(m, c, decl::nf(c), none());
        m,
        recursive_fields(m, g, cx, d, c);
        telescope(m, g, cx, &mut s, decl::np(d), kid(kid(d, 3), k), kid(d, 1));
        want(level::at_most(kid(kid(k, 0), 0), most), INVALID_SIGNATURE)
        }
        }
        }
    );
    any
    constructors(m, g, cx, d);
    crate::check::is_type(m, g, cx, t);
    end_scope(m, s)
    end_scope(m, s)
    finish(m, LIST, 0, out)
    fitting(
    g.draft = d;
    g.draft = draft;
    g.stage = stage as u64;
    g.stage = was;
    if !is_none(bound) {
    if faces(m, g, d) {
    knot::check(m, g, cx, &mut s, t, ty);
    let (draft, was) = (g.draft, g.stage);
    let (ty, by) = (tuple_type(m, kid(kid(d, 3), k)), shift(m, len(tele)));
    let (ty, t) = (knot::subst(m, none(), ty, by), tuple(m, indices));
    let cx = cof::outermost(m);
    let cx = cof::outermost(m);
    let cx = cof::outermost(m);
    let k = kan_type(m, g, cx, s, t, EXPECTED_TYPE);
    let mut any = false;
    let mut i = 0;
    let mut j = 0;
    let mut j = 0;
    let mut k = 0;
    let mut k = 0;
    let mut k = 0;
    let mut out = buffer(m);
    let mut s = parameters(m, g, cx, d);
    let mut s = parameters(m, g, cx, r);
    let mut s = scope_of(m, none(), none());
    let ty = later(m, &s.terms, ty);
    push_kids(&mut out, more, 0, len(more));
    s
    sorts(m, g, cx, d);
    store::forget(&mut m.memo);
    store::forget(&mut m.memo);
    telescope(m, g, cx, &mut s, 0, kid(d, 2), none());
    telescope(m, g, cx, &mut s, decl::np(d), tele, kid(d, 1));
    want(loose(t) <= n, UNBOUND_VARIABLE)
    while i < len(tele) {
    while j < decl::nf(c) {
    while j < n {
    while k < decl::nc(d) {
    while k < decl::nc(d) {
    while k < decl::ns(d) {
    within(decl::np(d) + len(tele), t);
    within(decl::np(d) + len(tele), ty);
    within(n, t);
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The typing of declarations: S1 to S5 over the table, and the faces with the declaration open.
/// So is each entry, which is then assumed.
/// The closed text is a pretype, with the declaration open at this stage.
/// The external fields before field `n`, then `more`.
/// The row `d`, which does not stand yet, may be admitted.
/// The text is a type, which fits in the universe `bound` if that is not none.
/// The text names nothing but the `n` variables in scope.
/// Under the parameters, `tele` is a telescope in the declaration's universe, and under it stand indices of the sort `k`.
/// Whether any constructor has a face.
fn at_stage(m: &mut M, g: &mut G, d: T, stage: usize, t: T) {
fn constructors(m: &mut M, g: &G, cx: T, d: T) {
fn externals(m: &mut M, c: T, n: usize, more: T) -> T {
fn faces(m: &mut M, g: &mut G, d: T) -> bool {
fn family(m: &mut M, g: &G, cx: T, d: T, tele: T, k: usize, indices: T) {
fn fitting(m: &mut M, g: &G, cx: T, s: &mut Scope, n: usize, t: T, bound: T) {
fn parameters(m: &mut M, g: &G, cx: T, d: T) -> Scope {
fn recursive_fields(m: &mut M, g: &G, cx: T, d: T, c: T) {
fn sorts(m: &mut M, g: &G, cx: T, d: T) {
fn telescope(m: &mut M, g: &G, cx: T, s: &mut Scope, n: usize, tele: T, bound: T) {
fn within(n: usize, t: T) {
pub fn data(m: &mut M, g: &mut G, d: T) {
pub fn record(m: &mut M, g: &G, r: T) {
use crate::open_text::{shift, tuple, tuple_type};
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, decl, level};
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
