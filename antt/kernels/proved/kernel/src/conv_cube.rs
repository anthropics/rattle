
















            0,
            FCOM,
            kid(v, 0),
            kid(v, 1),
            kid(v, 2),
            kid(v, 3),
            kid(v, 4),
            m,
        && cof::equivalent(m, cx, kid(a, 3), kid(b, 3))
        && knot::eq(m, g, cx, indices, kid(a, 4), kid(b, 4))
        && knot::eq(m, g, cx, none(), kid(a, 2), kid(b, 2))
        && knot::eq(m, g, cx, start, kid(a, 5), kid(b, 5))
        && knot::eq(m, g, cx, start, kid(a, 5), kid(b, 5))
        && lines(m, g, cx, always, indices, kid(a, 4), kid(b, 4))
        && lines(m, g, cx, kid(a, 3), ty, kid(a, 4), kid(b, 4))
        ),
        0,
        0,
        0,
        0,
        _ => false,
        _ => false,
        _ => knot::type_of(m, g, cx, v),
        a,
        a,
        b,
        b,
        BOX => mk5(
        CAP => knot::spines(m, g, cx, kid(a, 5), kid(b, 5)) && tubes(m, g, cx, none(), a, b),
        CAP,
        CAP,
        COE => coercions(m, g, cx, a, b),
        DATA1 => crate::open_data::same_sort(m, g, cx, a, b),
        decl::index_type(d, (aux(v) % PAIR) as usize),
        eta_v(m, g, cx, ty, a, b)
        false
        FCOE => formal_coercions(m, g, cx, a, b),
        FCOM => tubes(m, g, cx, none(), a, b),
        FHCOM => composites(m, g, cx, a, b),
        HCOM => composites(m, g, cx, a, b),
        kid(ty, 0),
        kid(ty, 0),
        kid(ty, 0),
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 1),
        kid(ty, 1),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 2),
        kid(ty, 2),
        kid(ty, 2),
        kid(ty, 3),
        kid(ty, 3),
        kid(ty, 3),
        kid(ty, 3),
        kid(ty, 4),
        kid(ty, 4),
        kid(v, 0),
        m,
        m,
        m,
        m,
        m,
        p,
        PCON1 => crate::open_data::same_path(m, g, cx, a, b),
        return false;
        return false;
        return false;
        return false;
        return false;
        tag(ty) == FCOM && eta_composite(m, g, cx, ty, a, b)
        TCOE => total_coercions(m, g, cx, a, b),
        VIN => mk4(m, VTY, 0, kid(v, 0), kid(v, 1), kid(v, 2), kid(v, 3)),
        VPROJ => knot::spines(m, g, cx, kid(a, 4), kid(b, 4)) && v_types(m, g, cx, a, b),
        VPROJ,
        VPROJ,
        VTY => v_types(m, g, cx, a, b),
    !is_none(own) && knot::eq(m, g, cx, none(), own, ty)
    ))
    );
    );
    );
    );
    aux(a) == aux(b) && level::equal(kid(a, 0), kid(b, 0))
    cof::same_dim(cx, kid(a, k), kid(b, k)) && cof::same_dim(cx, kid(a, k + 1), kid(b, k + 1))
    ends(cx, a, b, 0)
    given(at_levels(m, kid(v, 0), decl::param_type(d)))
    given(data::at_one(
    if !cof::same_dim(cx, kid(a, 0), kid(b, 0)) || !knot::eq(m, g, cx, none(), kid(a, 2), kid(b, 2))
    if !ends(cx, a, b, 0) || !lines(m, g, cx, always, none(), kid(a, 2), kid(b, 2)) {
    if !has_type(m, g, cx, ty, a) || !has_type(m, g, cx, ty, b) {
    if !one_instance(a, b) || !ends(cx, a, b, 1) {
    if !one_instance(a, b) || !ends(cx, a, b, 2) {
    if !under(m, g, cx, face, none(), kid(a, 1), kid(b, 1)) {
    knot::eq(m, g, cx, given(kid(ty, 2)), x, y) && under(m, g, cx, face, ty, a, b)
    knot::eq(m, g, cx, given(kid(ty, 2)), x, y) && under(m, g, cx, kid(ty, 3), ty, a, b)
    knot::eq(m, g, cx, given(start), kid(a, 3), kid(b, 3))
    knot::eq(m, g, cx, params, kid(a, 1), kid(b, 1))
    let always = mk0(m, TOP, 0);
    let always = mk0(m, TOP, 0);
    let always = mk0(m, TOP, 0);
    let at = app(m, kid(a, 4), kid(a, 2));
    let d = data::declaration_of(m, g, v);
    let d = data::declaration_of(m, g, v);
    let equiv = kan::equiv_type(m, g, kid(a, 1), kid(a, 2));
    let face = mk2(m, CEQ, 0, kid(a, 0), zero);
    let face = mk2(m, CEQ, 0, kid(ty, 0), zero);
    let indices = index_type(m, g, a, kid(a, 1));
    let indices = index_type(m, g, a, p);
    let own = match tag(v) {
    let p = app(m, kid(a, 3), kid(a, 1));
    let params = param_type(m, g, a);
    let params = param_type(m, g, a);
    let start = app(m, kid(a, 2), kid(a, 0));
    let start = mk3(m, DATA1, aux(a), kid(a, 0), kid(a, 1), at);
    let start = mk3(m, DATA1, aux(a), kid(a, 0), p, kid(a, 4));
    let ty = given(kid(a, 2));
    let x = mk5(
    let x = mk6(
    let y = mk5(
    let y = mk6(
    let zero = mk0(m, I0, 0);
    let zero = mk0(m, I0, 0);
    lines(m, g, cx, always, params, kid(a, 3), kid(b, 3))
    match tag(a) {
    match tag(a) {
    tubes(m, g, cx, ty, a, b) && knot::eq(m, g, cx, ty, kid(a, 5), kid(b, 5))
    under(m, g, cx, face, given(equiv), kid(a, 3), kid(b, 3))
    {
    }
    }
    }
    }
    }
    }
    }
    }
    } else if tag(ty) == VTY {
    } else {
    };
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Congruence and η at the formers of the cube. The two sides of a congruence have one tag.
/// [r, s, A, φ, line] of two FCOM or CAP (`ty` is none), or of two HCOM or FHCOM (`ty` is A).
/// FCOE: [levels, p, r, s, D, t]
/// HCOM or FHCOM.
/// Kids `k` and `k + 1`.
/// TCOE: [levels, r, s, P, δ, t]
/// The first four kids of two VTY or VPROJ.
/// The least type of `v` is `ty`. (A V type or a composite may come to a universe, and the rules are cumulative.)
/// Two head forms of the cube.
/// Two LEVELED nodes of one tag name one instance of one item.
/// Two neutrals of the cube.
/// η at a VTY or an FCOM.
fn ends(cx: T, a: T, b: T, k: usize) -> bool {
fn eta_composite(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn eta_v(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
fn has_type(m: &mut M, g: &G, cx: T, ty: T, v: T) -> bool {
fn index_type(m: &mut M, g: &G, v: T, p: T) -> T {
fn param_type(m: &mut M, g: &G, v: T) -> T {
pub fn coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn composites(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn eta(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn formal_coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn heads(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn neutrals(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn one_instance(a: T, b: T) -> bool {
pub fn total_coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
pub fn tubes(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn v_types(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
use crate::conv_base::*;
use crate::prelude::*;
use crate::{cof, data, decl, kan, level};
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
