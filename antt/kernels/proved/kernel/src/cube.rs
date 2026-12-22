






















            app(m, f, kid(v, 4))
            let f = mk1(m, PROJ, 0, kid(v, 3));
            return false;
            return false;
            || !knot::conv(m, g, kid(all, k), ty, kid(x, 3), kid(y, 3))
        && equivalent(m, cx, kid(x, 3), kid(y, 3))
        && same_dim(cx, kid(x, 1), kid(y, 1))
        && same_tube(m, g, cx, kid(x, 3), kid(x, 4), kid(y, 4))
        && same_type(m, g, cx, kid(x, 2), kid(y, 2))
        _ => none(),
        _ => none(),
        _ => none(),
        _ => none(),
        APP => path_on_face(m, g, cx, v),
        app(m, kid(v, 4), kid(v, 1))
        BOX => box_on_face(m, cx, v),
        CAP => cap(m, g, cx, v),
        CAP => cap_on_face(m, cx, v),
        COE | LCOE => at_rest(cx, v, 0, 3),
        data::at_kids(m, kid(head, 0), decl::boundary(c), v, 1, len(v))
        EAPP => ext_app(m, g, cx, kid(v, 0), kid(v, 1)),
        FCOE => at_rest(cx, v, 2, 5),
        FCOM => cap_or_tube(m, cx, v, 2),
        HCOM | FHCOM => cap_or_tube(m, cx, v, 5),
        I0 => kid(v, at),
        I0 => {
        I1 => kid(v, 4),
        I1 => kid(v, at + 1),
        if !same_line(m, g, kid(all, k), a, b) {
        if !same_type(m, g, kid(all, k), kid(x, 1), kid(y, 1))
        inst(m, ty, 2, r)
        k += 1;
        k += 1;
        kid(kid(v, 4), 5)
        kid(kid(v, 5), 6)
        kid(ty, 2)
        kid(v, 1)
        kid(v, 3)
        kid(v, 5)
        kid(v, 5)
        kid(v, 6)
        kid(v, cap)
        kid(v, then)
        knot::whnf(m, g, cx, ty)
        mk4(m, COE, 0, kid(v, 1), kid(v, 0), kid(v, 4), kid(v, 5))
        none()
        none()
        none()
        none()
        none()
        none()
        none()
        none()
        none()
        none()
        OUTS => out_s(m, g, cx, kid(v, 0)),
        PCON1 => crate::open_data::on_face(m, g, cx, v),
        return false;
        return inst(m, e, 0, r);
        return kid(t, 0);
        return none();
        return none();
        return none();
        return true;
        return true;
        SPLIT => component(m, cx, v),
        TCOE => at_rest(cx, v, 1, 5),
        ty
        VIN => at_end(cx, v, 4),
        VPROJ => vproj(m, g, cx, v),
        VPROJ => vproj_at_end(m, cx, v),
        VTY => at_end(cx, v, 1),
        {
        }
        }
        }
    if !same_dim(cx, kid(x, 0), kid(y, 0)) || !same_type(m, g, cx, kid(x, 2), kid(y, 2)) {
    if ends_meet(cx, v, 0) {
    if ends_meet(cx, v, 0) {
    if ends_meet(cx, v, 0) {
    if ends_meet(cx, v, at) {
    if former(e) == ELAM {
    if former(ty) != EXT {
    if holds(m, cx, kid(v, 0)) {
    if holds(m, cx, phi) {
    if holds(m, cx, phi) {
    if is_none(ty) {
    if len(v) != from + decl::dims(c) || decl::dims(c) == 0 {
    if same(a, b) {
    if same(kid(x, 1), kid(y, 1)) && same(kid(x, 3), kid(y, 3)) {
    if tag(head) != PATHCON || data::is_open(g, aux(head) / PAIR) {
    if tag(kid(v, 4)) == VIN && same_v(m, g, cx, v, kid(v, 4)) {
    if tag(kid(v, 5)) == BOX && same_composite(m, g, cx, v, kid(v, 5)) {
    if tag(t) == INS {
    if tag(ty) == SUB && holds(m, cx, kid(ty, 1)) {
    knot::conv_ty(m, g, cx, a, b)
    let a = app(m, a, z);
    let all = clauses(m, cx, face);
    let all = clauses(m, cx, phi);
    let b = app(m, b, z);
    let c = decl::con(d, (aux(head) % PAIR) as usize);
    let d = data::declaration_of(m, g, head);
    let face = mk2(m, CEQ, 0, kid(x, 0), zero);
    let from = 1 + decl::np(d) + decl::nf(c);
    let head = kid(v, 0);
    let mut k = 0;
    let mut k = 0;
    let phi = data::at_kids(m, kid(head, 0), decl::face(c), v, from, len(v));
    let phi = inst(m, ty, 1, r);
    let sort = mk0(m, DIMT, 0);
    let ty = head_type(m, g, cx, e);
    let ty = head_type(m, g, cx, t);
    let ty = kan::equiv_type(m, g, kid(x, 1), kid(x, 2));
    let ty = knot::type_of(m, g, cx, v);
    let z = fvar(m, above(above(top(cx), a), b), sort);
    let zero = mk0(m, I0, 0);
    match end_of(cx, kid(v, 0)) {
    match end_of(cx, kid(v, 0)) {
    match tag(v) {
    match tag(v) {
    same(a, b) || knot::conv_ty(m, g, cx, a, b)
    same_dim(cx, kid(v, at), kid(v, at + 1))
    same_dim(cx, kid(x, 0), kid(y, 0))
    same_equivs(m, g, all, x, y)
    true
    true
    while k < len(all) {
    while k < len(all) {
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
    }
    }
    }
    }
    } else if holds(m, cx, kid(v, 2)) {
    } else if holds(m, cx, kid(v, 3)) {
    } else if holds(m, cx, kid(v, 3)) {
    } else if holds(m, cx, kid(v, 3)) {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The rules that read ends, faces and boundaries.
/// Kid `then`, if the ends from `at` on meet.
/// Of a VTY or VIN.
/// Of an HCOM, FHCOM or FCOM.
/// One step of a SPLIT, COE, HCOM, VTY, VIN, VPROJ, FCOM, BOX, CAP, FHCOM, LCOE, FCOE, TCOE or applied PATHCON whose ends meet or
/// One step of an EAPP, OUTS, VPROJ or CAP with its principal as it stands (exposed): β, or the boundary of its type; else none.
/// The domains and equivalences that two nodes carry, in each of a LIST of contexts.
/// The head form of the type of a neutral; none of anything else.
/// Two lines of types.
/// Two nodes carry equal r, A, B and e. V is not injective in the model, so typing does not say so.
/// Two nodes carry equal r, s, A, φ and B.
/// whose face holds; else none.
fn at_end(cx: T, v: T, at: usize) -> T {
fn at_rest(cx: T, v: T, at: usize, then: usize) -> T {
fn box_on_face(m: &mut M, cx: T, v: T) -> T {
fn cap(m: &mut M, g: &G, cx: T, v: T) -> T {
fn cap_on_face(m: &mut M, cx: T, v: T) -> T {
fn cap_or_tube(m: &mut M, cx: T, v: T, cap: usize) -> T {
fn component(m: &mut M, cx: T, v: T) -> T {
fn ends_meet(cx: T, v: T, at: usize) -> bool {
fn ext_app(m: &mut M, g: &G, cx: T, e: T, r: T) -> T {
fn head_type(m: &mut M, g: &G, cx: T, v: T) -> T {
fn out_s(m: &mut M, g: &G, cx: T, t: T) -> T {
fn path_on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
fn same_composite(m: &mut M, g: &G, cx: T, x: T, y: T) -> bool {
fn same_equivs(m: &mut M, g: &G, all: T, x: T, y: T) -> bool {
fn same_line(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn same_tube(m: &mut M, g: &G, cx: T, phi: T, a: T, b: T) -> bool {
fn same_type(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
fn same_v(m: &mut M, g: &G, cx: T, x: T, y: T) -> bool {
fn vproj(m: &mut M, g: &G, cx: T, v: T) -> T {
fn vproj_at_end(m: &mut M, cx: T, v: T) -> T {
pub fn eliminate(m: &mut M, g: &G, cx: T, v: T) -> T {
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
use crate::cof::{clauses, end_of, equivalent, holds, same_dim};
use crate::prelude::*;
use crate::{data, decl, kan};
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
}
