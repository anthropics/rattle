// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules that read ends, faces and boundaries.
use crate::cof::{clauses, end_of, equivalent, holds, same_dim};
use crate::prelude::*;
use crate::{data, decl, kan};

#[inline(always)]
fn ends_meet(cx: T, v: T, at: usize) -> bool {
    same_dim(cx, kid(v, at), kid(v, at + 1))
}

/// Kid `then`, if the ends from `at` on meet.
#[inline(always)]
fn at_rest(cx: T, v: T, at: usize, then: usize) -> T {
    if ends_meet(cx, v, at) {
        kid(v, then)
    } else {
        none()
    }
}

fn component(m: &mut M, cx: T, v: T) -> T {
    if holds(m, cx, kid(v, 0)) {
        kid(v, 1)
    } else if holds(m, cx, kid(v, 2)) {
        kid(v, 3)
    } else {
        none()
    }
}

/// Of an HCOM, FHCOM or FCOM.
fn cap_or_tube(m: &mut M, cx: T, v: T, cap: usize) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, cap)
    } else if holds(m, cx, kid(v, 3)) {
        app(m, kid(v, 4), kid(v, 1))
    } else {
        none()
    }
}

/// Of a VTY or VIN.
fn at_end(cx: T, v: T, at: usize) -> T {
    match end_of(cx, kid(v, 0)) {
        I0 => kid(v, at),
        I1 => kid(v, at + 1),
        _ => none(),
    }
}

fn vproj_at_end(m: &mut M, cx: T, v: T) -> T {
    match end_of(cx, kid(v, 0)) {
        I0 => {
            let f = mk1(m, PROJ, 0, kid(v, 3));
            app(m, f, kid(v, 4))
        }
        I1 => kid(v, 4),
        _ => none(),
    }
}

fn box_on_face(m: &mut M, cx: T, v: T) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, 6)
    } else if holds(m, cx, kid(v, 3)) {
        kid(v, 5)
    } else {
        none()
    }
}

fn cap_on_face(m: &mut M, cx: T, v: T) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, 5)
    } else if holds(m, cx, kid(v, 3)) {
        mk4(m, COE, 0, kid(v, 1), kid(v, 0), kid(v, 4), kid(v, 5))
    } else {
        none()
    }
}

fn path_on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    let head = kid(v, 0);
    if tag(head) != PATHCON || data::is_open(g, aux(head) / PAIR) {
        return none();
    }
    let d = data::declaration_of(m, g, head);
    let c = decl::con(d, (aux(head) % PAIR) as usize);
    let from = 1 + decl::np(d) + decl::nf(c);
    if len(v) != from + decl::dims(c) || decl::dims(c) == 0 {
        return none();
    }
    let phi = data::at_kids(m, kid(head, 0), decl::face(c), v, from, len(v));
    if holds(m, cx, phi) {
        data::at_kids(m, kid(head, 0), decl::boundary(c), v, 1, len(v))
    } else {
        none()
    }
}

/// One step of a SPLIT, COE, HCOM, VTY, VIN, VPROJ, FCOM, BOX, CAP, FHCOM, LCOE, FCOE, TCOE or applied PATHCON whose ends meet or
/// whose face holds; else none.
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    match tag(v) {
        SPLIT => component(m, cx, v),
        COE | LCOE => at_rest(cx, v, 0, 3),
        FCOE => at_rest(cx, v, 2, 5),
        TCOE => at_rest(cx, v, 1, 5),
        HCOM | FHCOM => cap_or_tube(m, cx, v, 5),
        FCOM => cap_or_tube(m, cx, v, 2),
        VTY => at_end(cx, v, 1),
        VIN => at_end(cx, v, 4),
        VPROJ => vproj_at_end(m, cx, v),
        BOX => box_on_face(m, cx, v),
        CAP => cap_on_face(m, cx, v),
        APP => path_on_face(m, g, cx, v),
        PCON1 => crate::open_data::on_face(m, g, cx, v),
        _ => none(),
    }
}

/// The head form of the type of a neutral; none of anything else.
fn head_type(m: &mut M, g: &G, cx: T, v: T) -> T {
    let ty = knot::type_of(m, g, cx, v);
    if is_none(ty) {
