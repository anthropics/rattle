
































            && aux(kid(t, 0)) + 1 == aux(t)
            && tag(kid(t, 1)) == BOT
            && tag(kid(t, 2)) == ABORT
            t = kid(t, 1)
            t = kid(t, 3)
            want(cof::holds(m, cx, psi), COFIBRATION_NOT_ENTAILED);
        && same(kid(face, 0), kid(t, 0))
        && same(kid(face, 1), kid(t, 2))
        && tag(face) == COR
        ends[aux(r) as usize]
        EXT_BOUNDARY_SCOPE,
        ext_parts(m, g, cx, s, inner_ext(t))
        false
        false
        holds_at(m, kid(face, 0), ends) & holds_at(m, kid(face, 1), ends)
        holds_at(m, kid(face, 0), ends) | holds_at(m, kid(face, 1), ends)
        if cof::holds(m, cx, phi) {
        is_one(kid(face, 0), ends) == is_one(kid(face, 1), ends)
        k
        knot::sides(m, g, cx, s, t, ty);
        let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
        let a = val(m, s, t, 0);
        let k = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
        no!(advice::check::other_v(v, knot::whnf(m, g, cx, ty)))
        on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
        return false;
        return later(m, &s.terms, face);
        t = inner_ext(t);
        tag(kid(t, 0)) == EXT
        tag(kid(t, 1)) == BOT || holds_at(m, kid(t, 1), &ends),
        true
        true
        val(m, s, t, 0),
        val(m, s, t, 0),
        val(m, s, t, 0),
        val(m, s, t, 0),
        val(m, s, t, 1),
        val(m, s, t, 1),
        val(m, s, t, 1),
        val(m, s, t, 1),
        val(m, s, t, 2),
        val(m, s, t, 2),
        val(m, s, t, 2),
        val(m, s, t, 3),
        val(m, s, t, 3),
        val(m, s, t, 3),
        val(m, s, t, 4),
        val(m, s, t, 4),
        want((aux(r) as usize) < ends.len(), EXT_BOUNDARY_SCOPE);
        want(tag(face) == BOT, EXT_BOUNDARY_SCOPE);
        want(tag(r) == I0, EXT_BOUNDARY_SCOPE);
        || k == BVAR
        || k == CLO
        || k == COFT
        || k == LET
        || k == PRF
        || k == THE
        || k == WCLO
        }
        } else {
    )
    );
    );
    );
    );
    );
    a
    advice::check::cube_whole(t, text(ext));
    advice::check::writable(k);
    advice::stack(&m.adv);
    advice::stack(&m.adv);
    advice::tick(&mut m.adv, 1);
    agree_under(m, g, cx, both, ty, a, b)
    agree_under(m, g, cx, kid(sub, 1), kid(sub, 0), x, kid(sub, 2))
    agree_under(m, g, cx, phi, a, back, cap)
    agree_under(m, g, cx, phi, a, body, u);
    agree_under(m, g, cx, phi, b, image, y)
    agree_under(m, g, cx, phi, ty, start, cap)
    app(m, line, to)
    assert!(
    assert!(ends.len() == n);
    assert!(tag(t) == LAM);
    assume(m, cx, s, dim, dim);
    assume(m, cx, s, dim, dim);
    check_split(m, g, cx, s, t, form)
    check_split(m, g, cx, s, t, k);
    check_under(m, g, cx, s, phi, kid(t, 1), k);
    check_under(m, g, cx, s, phi, kid(t, 3), equiv);
    check_under(m, g, cx, s, phi, kid(t, 4), a);
    check_under(m, g, cx, s, phi, t, ty);
    checked_as(m, g, cx, s, kid(t, 1), DIMT);
    ext_parts(m, g, cx, s, t)
    forget(s, next)
    forget(s, next);
    forget(s, next);
    if !same(v, ty) && !knot::conv_ty(m, g, cx, v, ty) {
    if is_system_on(face, t) {
    if k == DIMT
    if tag(face) == CEQ {
    if tag(r) == BVAR {
    infer_v(m, g, cx, s, t);
    inst(m, ext, 0, r)
    k
    k
    k
    k != APP && k != CASES || len(text(v)) > 1
    kan_type(m, g, cx, s, kid(t, 0), NOT_KAN);
    kan_type(m, g, cx, s, kid(t, 2), NOT_KAN);
    kid(headed(m, g, cx, ty, SUB, TYPE_MISMATCH), 0)
    kid(t, 0)
    knot::check(m, g, cx, s, kid(t, 3), start);
    knot::check(m, g, cx, s, kid(t, 4), v);
    knot::check(m, g, cx, s, kid(t, 5), f);
    later(m, &s.terms, t)
    let (a, b) = (val(m, s, t, 1), val(m, s, t, 2));
    let (a, b) = (val(m, s, t, 1), val(m, s, t, 3));
    let (a, phi, u) = (inst(m, ext, 0, i), inst(m, ext, 1, i), inst(m, ext, 2, i));
    let (f, x) = (mk1(m, PROJ, 0, e), val(m, s, t, 4));
    let (from, to, a, b) = (
    let (from, to, phi, b) = (
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
    let (r, a, b, e) = (
    let (r, a, b, e) = (
    let a = checked_as(m, g, cx, s, kid(t, 0), PRE);
    let a = val(m, s, t, 2);
    let a = val(m, s, t, 2);
    let back = mk4(m, COE, 0, to, from, b, side);
    let body = checked(m, g, cx, s, kid(t, 0), a);
    let both = mk2(m, CAND, 0, phi, psi);
    let cap = checked(m, g, cx, s, kid(t, 5), a);
    let cap = checked(m, g, cx, s, kid(t, 6), a);
    let dim = mk0(m, DIMT, 0);
    let either = mk2(m, COR, 0, phi, psi);
    let ends = advice::check::ends_on(&mut m.adv, kid(t, 1), kid(t, 2), n);
    let equiv = kan::equiv_type(m, g, a, b);
    let ext = headed(m, g, cx, ty, EXT, EXPECTED_PATH);
    let ext = headed(m, g, cx, ty, EXT, EXPECTED_PATH);
    let f = composite(m, g, cx, s, t);
    let f = composite(m, g, cx, s, t);
    let far = app(m, b, to);
    let form = knot::opened(m, g, cx, ty);
    let from = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    let i = assume(m, cx, s, dim, ext);
    let image = app(m, f, x);
    let k = former(v);
    let k = if aux(t) == 0 {
    let k = kan_type(m, g, cx, s, kid(t, 2), EXPECTED_TYPE);
    let k = kan_type(m, g, cx, s, kid(t, 2), EXPECTED_TYPE);
    let k = knot::sort_of(m, g, cx, s, row);
    let line = line_of_types(m, g, cx, s, kid(t, 2));
    let lines = mk2(m, PI, 0, dim, ty);
    let n = val(m, s, t, 4);
    let phi = at_zero(m, r);
    let phi = at_zero(m, r);
    let phi = checked_as(m, g, cx, s, face, COFT);
    let phi = on_face(m, g, cx, s, kid(t, 0), kid(t, 1), ty);
    let phi = on_face(m, g, cx, s, kid(t, 3), kid(t, 4), lines);
    let phi = on_face(m, g, cx, s, kid(t, 3), kid(t, 5), far);
    let psi = on_face(m, g, cx, s, kid(t, 2), kid(t, 3), ty);
    let r = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    let r = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    let r = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    let row = live_row(m, cx, s, t);
    let side = val(m, s, t, 5);
    let start = app(m, line, from);
    let start = app(m, n, r);
    let sub = headed(m, g, cx, ty, SUB, TYPE_MISMATCH);
    let to = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let v = v_type(m, g, cx, s, t);
    let v = v_type(m, g, cx, s, t);
    let x = checked(m, g, cx, s, kid(t, 0), kid(sub, 0));
    let y = checked(m, g, cx, s, kid(t, 5), b);
    let zero = mk0(m, I0, 0);
    mk0(m, PRE, 0)
    mk2(m, CEQ, 0, r, zero)
    mk4(m, VTY, 0, r, a, b, e)
    mk5(m, FCOM, 0, from, to, a, phi, b)
    on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
    own_faces(m, t, aux(t) as usize + 1);
    phi
    same_type(m, g, cx, f, ty, ANNOTATION_MISMATCH);
    same_v(m, g, cx, v, ty);
    sides(m, g, cx, s, t, ty)
    t
    tag(t) == SPLIT
    tube(m, g, cx, s, t, a, cap);
    tube(m, g, cx, s, t, k, a);
    val(m, s, t, 2)
    val(m, s, t, 2)
    want(
    want(aux(t) == aux(text(ext)), EXPECTED_PATH);
    want(cof::holds(m, cx, either), COFIBRATION_NOT_ENTAILED);
    want(no_binder_sort(form), TYPE_MISMATCH);
    while aux(t) != 0 {
    while tag(t) == SPLIT {
    {
    }
    }
    }
    }
    }
    }
    }
    } else if tag(face) == CAND {
    } else if tag(face) == COR {
    } else if tag(face) == TOP {
    } else if tag(r) == I1 {
    } else {
    } else {
    } else {
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The typing rules of systems, subtypes, extension types, Kan operations, V and composites.
/// `face` is a cofibration, whose value is the answer, and `t` has the type under it. Each row of a system is checked once.
/// A dimension of a face, where the bound ones are at these ends.
/// A row whose face holds, if there is one.
/// Of [r, A, B, e, …]: they make a V type; the answer is its UNIV.
/// Of [r, s, _, φ, N, …]: the tube N lies in `ty` and meets the value `cap`.
/// Of [r, s, A, φ, B, …]: they make a composite type, which is the answer.
/// The EXT of the dimensions that follow.
/// The faces of the extension type are on its own `n` dimensions, and can hold.
/// The parts of an EXT, under its dimension and those that follow.
/// The premises that COE and LCOE share, and their type.
/// The same; the answer is the type.
/// The text is a cofibration on the bound dimensions alone; the answer is whether it holds at these ends.
/// The text is a line of types; the answer is its value.
/// The two sides of a SPLIT have the type under their faces, and agree where both hold.
/// The value, as it stands, is not 𝕀, 𝔽 or [φ].
fn at_zero(m: &mut M, r: T) -> T {
fn check_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
fn composite(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn ext_parts(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn holds_at(m: &mut M, face: T, ends: &Vec<bool>) -> bool {
fn inner_ext(t: T) -> T {
fn is_one(r: T, ends: &Vec<bool>) -> bool {
fn is_system_on(face: T, t: T) -> bool {
fn line_of_types(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
fn live_row(m: &mut M, cx: T, s: &Scope, mut t: T) -> T {
fn no_binder_sort(v: T) -> bool {
fn own_faces(m: &mut M, mut t: T, n: usize) {
fn same_v(m: &mut M, g: &G, cx: T, v: T, ty: T) {
fn v_type(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn check_box(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_elam(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_in_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_system(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn check_vin(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn infer_cap(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_coe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_eapp(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_ext(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_hcom(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_out_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_v(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn infer_vproj(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn on_face(m: &mut M, g: &G, cx: T, s: &mut Scope, face: T, t: T, ty: T) -> T {
pub fn sides(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
pub fn sort_of_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn sort_of_sub(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
pub fn tube(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T, cap: T) {
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, kan};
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
}
}
}
}
}
}
}
