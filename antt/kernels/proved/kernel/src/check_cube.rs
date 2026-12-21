// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules of systems, subtypes, extension types, Kan operations, V and composites.
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, kan};

/// The two sides of a SPLIT have the type under their faces, and agree where both hold.
pub fn sides(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let phi = on_face(m, g, cx, s, kid(t, 0), kid(t, 1), ty);
    let psi = on_face(m, g, cx, s, kid(t, 2), kid(t, 3), ty);
    let both = mk2(m, CAND, 0, phi, psi);
    let (a, b) = (val(m, s, t, 1), val(m, s, t, 3));
    agree_under(m, g, cx, both, ty, a, b)
}

fn is_system_on(face: T, t: T) -> bool {
    tag(t) == SPLIT
        && tag(face) == COR
        && same(kid(face, 0), kid(t, 0))
        && same(kid(face, 1), kid(t, 2))
}

/// `face` is a cofibration, whose value is the answer, and `t` has the type under it. Each row of a system is checked once.
pub fn on_face(m: &mut M, g: &G, cx: T, s: &mut Scope, face: T, t: T, ty: T) -> T {
    if is_system_on(face, t) {
        knot::sides(m, g, cx, s, t, ty);
        return later(m, &s.terms, face);
    }
    let phi = checked_as(m, g, cx, s, face, COFT);
    check_under(m, g, cx, s, phi, t, ty);
    phi
}

fn check_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
    let either = mk2(m, COR, 0, phi, psi);
    want(cof::holds(m, cx, either), COFIBRATION_NOT_ENTAILED);
    sides(m, g, cx, s, t, ty)
}

/// The value, as it stands, is not 𝕀, 𝔽 or [φ].
fn no_binder_sort(v: T) -> bool {
    let k = former(v);
    if k == DIMT
        || k == COFT
        || k == PRF
        || k == BVAR
        || k == CLO
        || k == WCLO
        || k == THE
        || k == LET
    {
        return false;
    }
    k != APP && k != CASES || len(text(v)) > 1
}

pub fn check_system(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let form = knot::opened(m, g, cx, ty);
    want(no_binder_sort(form), TYPE_MISMATCH);
    check_split(m, g, cx, s, t, form)
}

/// A row whose face holds, if there is one.
fn live_row(m: &mut M, cx: T, s: &Scope, mut t: T) -> T {
    while tag(t) == SPLIT {
        let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
        if cof::holds(m, cx, phi) {
            t = kid(t, 1)
        } else {
            want(cof::holds(m, cx, psi), COFIBRATION_NOT_ENTAILED);
            t = kid(t, 3)
        }
    }
    t
}

pub fn sort_of_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let row = live_row(m, cx, s, t);
    let k = knot::sort_of(m, g, cx, s, row);
    check_split(m, g, cx, s, t, k);
    k
}

pub fn sort_of_sub(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let a = checked_as(m, g, cx, s, kid(t, 0), PRE);
    on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
    mk0(m, PRE, 0)
}

pub fn check_in_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let sub = headed(m, g, cx, ty, SUB, TYPE_MISMATCH);
    let x = checked(m, g, cx, s, kid(t, 0), kid(sub, 0));
    agree_under(m, g, cx, kid(sub, 1), kid(sub, 0), x, kid(sub, 2))
}

pub fn infer_out_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    kid(headed(m, g, cx, ty, SUB, TYPE_MISMATCH), 0)
}

/// A dimension of a face, where the bound ones are at these ends.
fn is_one(r: T, ends: &Vec<bool>) -> bool {
    if tag(r) == BVAR {
        want((aux(r) as usize) < ends.len(), EXT_BOUNDARY_SCOPE);
        ends[aux(r) as usize]
    } else if tag(r) == I1 {
        true
    } else {
        want(tag(r) == I0, EXT_BOUNDARY_SCOPE);
        false
    }
}

/// The text is a cofibration on the bound dimensions alone; the answer is whether it holds at these ends.
fn holds_at(m: &mut M, face: T, ends: &Vec<bool>) -> bool {
    advice::stack(&m.adv);
    advice::tick(&mut m.adv, 1);
    if tag(face) == CEQ {
        is_one(kid(face, 0), ends) == is_one(kid(face, 1), ends)
    } else if tag(face) == CAND {
        holds_at(m, kid(face, 0), ends) & holds_at(m, kid(face, 1), ends)
    } else if tag(face) == COR {
        holds_at(m, kid(face, 0), ends) | holds_at(m, kid(face, 1), ends)
    } else if tag(face) == TOP {
        true
    } else {
        want(tag(face) == BOT, EXT_BOUNDARY_SCOPE);
        false
    }
}

/// The EXT of the dimensions that follow.
fn inner_ext(t: T) -> T {
    assert!(
        tag(kid(t, 0)) == EXT
            && aux(kid(t, 0)) + 1 == aux(t)
            && tag(kid(t, 1)) == BOT
            && tag(kid(t, 2)) == ABORT
    );
    kid(t, 0)
}

/// The faces of the extension type are on its own `n` dimensions, and can hold.
fn own_faces(m: &mut M, mut t: T, n: usize) {
    while aux(t) != 0 {
        t = inner_ext(t);
    }
    let ends = advice::check::ends_on(&mut m.adv, kid(t, 1), kid(t, 2), n);
    assert!(ends.len() == n);
    want(
        tag(kid(t, 1)) == BOT || holds_at(m, kid(t, 1), &ends),
        EXT_BOUNDARY_SCOPE,
    )
}

/// The parts of an EXT, under its dimension and those that follow.
fn ext_parts(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    advice::stack(&m.adv);
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    assume(m, cx, s, dim, dim);
    let k = if aux(t) == 0 {
        let k = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
        let a = val(m, s, t, 0);
        on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
