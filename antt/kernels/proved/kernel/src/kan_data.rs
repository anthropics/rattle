






















        0,
        applied(m, kid(h, 4), kid(h, 2)),
        applied(m, kid(v, 3), kid(v, 2)),
        applied(m, l, r),
        applied(m, p, s),
        applied(m, p, s),
        back(m, d, v, c, y, tube),
        bvar(m, 0),
        cap,
        con_line(m, d, v, c),
        dim_lam(m, tube),
        dim_lam(m, tube),
        FHCOM,
        finish(m, TUPLE, 0, params),
        here(m, kid(h, 4)),
        k += 1;
        kid(h, 0),
        kid(h, 0),
        kid(h, 1),
        kid(h, 2),
        kid(h, 3),
        kid(h, 3),
        kid(h, 4),
        kid(h, 5),
        m,
        mk3(m, DATA1, aux(v), kid(v, 0), end, indices),
        mk4(m, ELIM1, aux(x), kid(x, 0), e, start, kid(h, 5)),
        motive_line(m, d, x, e, indices, filler),
        motive_line(m, d, x, e, indices, filler),
        move_index(m, d, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4)),
        out.push(mk1(m, PROJ, k as u64, tuple));
        return mk1(m, CON1, c.con, fields);
        return t;
        return t;
        slice(m, LIST, 0, kid(x, 0), 0, len(kid(x, 0)) - 1),
        stage(m, v, c, y),
        stage_target(m, v, c, y),
        tcoe_con(m, d, v, c),
        w,
    (aux(x) % PAIR) as usize
    );
    );
    );
    );
    );
    );
    );
    );
    ];
    applied(m, f, z)
    assert!(tag(kid(x, 0)) == LIST);
    back(m, d, v, c, kid(v, 2), it)
    dim_lam(m, body)
    dim_lam(m, body)
    dim_lam(m, moved)
    finish(m, tag, aux, kids)
    if decl::ni(d, second(v)) == 0 {
    if decl::ni(d, second(x)) == 0 {
    if tag(c.dims) == NIL {
    kan_type::rule(m, g, codes::COM, &args)
    kids.push(mk1(m, PROJ, (decl::np(d) + second(x)) as u64, e));
    kids.push(t);
    let (end, l) = (applied(m, kid(v, 3), kid(v, 2)), con_line(m, d, v, c));
    let (end, l) = (applied(m, p, s), dim_lam(m, moved));
    let (fields, p) = (move_fields(m, v, c, y), applied(m, kid(v, 3), y));
    let (indices, start) = (here(m, kid(h, 4)), applied(m, kid(h, 4), kid(h, 2)));
    let (indices, start, end) = (
    let (l, t) = (
    let (l, t) = (dim_lam(m, moved), tcoe(m, v, r, s, p, start, kid(h, 5)));
    let (lv, p, z) = (
    let (p, indices) = (
    let (r, s) = (kid(v, 0), kid(v, 1));
    let (r, s, p) = (kid(v, 1), kid(v, 2), kid(v, 3));
    let (r, s, p, y) = (kid(v, 1), kid(v, 2), kid(v, 3), bvar(m, 0));
    let (target, it, l) = (
    let (tube, end, indices) = (
    let (ty, tube) = (land(m, d, v), dim_lam(m, tube));
    let (ty, tube, cap) = (
    let (w, tube) = (bvar(m, 0), here(m, kid(h, 4)));
    let (z, indices) = (bvar(m, 0), here(m, f));
    let args = [
    let body = finish(m, APP, 0, kids);
    let body = mk3(m, WCLO, 0, t, lv, p);
    let cap = mk4(m, ELIM1, aux(x), kid(x, 0), e, indices, kid(h, 5));
    let cap = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), kid(h, 5));
    let fields = move_fields(m, v, c, y);
    let filler = mk6(
    let filler = mk6(m, FCOE, aux(x), lv, p, kid(h, 2), z, kid(h, 4), kid(h, 5));
    let it = stage(m, v, c, kid(v, 2));
    let l = along(m, decl::fields_type(c.row), kid(v, 0), kid(v, 3));
    let l = along(m, decl::index_type(d, second(x)), kid(x, 0), p);
    let moved = move_index(m, d, v, r, s, p, indices);
    let moved = move_index(m, d, v, z, kid(v, 2), kid(v, 3), target);
    let moved = move_index(m, d, x, z, s, p, indices);
    let mut k = 0;
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut params = buffer(m);
    let p = applied(m, kid(v, 3), y);
    let p = here(m, p);
    let start = applied(m, f, r);
    let t = tcoe(m, x, r, s, p, start, kid(v, 3));
    let target = stage_target(m, v, c, z);
    let tube = here(m, kid(h, 4));
    let tube = mk4(m, ELIM1, aux(x), kid(x, 0), e, indices, tube);
    let tube = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), tube);
    let tube = tcoe(m, v, y, s, p, target, it);
    let z = bvar(m, 0);
    let z = bvar(m, 0);
    mk3(m, DATA1, aux(v), kid(v, 0), p, indices)
    mk4(m, COE, 0, kid(h, 2), kid(h, 3), l, t)
    mk4(m, COE, 0, kid(v, 1), y, l, c.fields)
    mk4(m, COE, 0, r, s, l, indices)
    mk4(m, PCON1, c.con, kid(v, 0), p, fields, c.dims)
    mk4(m, WCLO, 0, decl::target(c.row), kid(v, 0), fields, p)
    mk6(m, FCOE, aux(v), kid(v, 0), end, kid(h, 2), kid(h, 3), l, t)
    mk6(m, FCOE, aux(v), kid(v, 0), end, y, kid(v, 1), l, t)
    mk6(m, FCOE, aux(x), kid(x, 0), end, r, s, l, t)
    mk6(m, FHCOM, 0, kid(h, 0), kid(h, 1), ty, kid(h, 3), tube, cap)
    mk6(m, FHCOM, 0, s, r, ty, face, tube, cap)
    mk6(m, TCOE, aux(x), kid(x, 0), r, s, p, indices, t)
    pub con: u64,
    pub dims: T,
    pub fields: T,
    pub row: T,
    push_entries(m, &mut kids, indices, decl::ni(d, second(x)));
    push_entries(m, &mut params, e, decl::np(d));
    push_kids(&mut kids, v, from, to);
    while k < n {
    }
    }
    }
    }
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Nothing here computes. `x` is a node that names the sort and its levels, and `d` the declaration.
//! The right sides of the Kan operations at data, and of the eliminator on formal composites, as the proof's rules write them.
/// `f` at the innermost variable.
/// `t`, formally coerced from `y` back to the start.
/// `λ z.` a text under the tuple of parameters, along the line `p`.
/// `λ z.` the motive of the ELIM `x`, of the tuple `e`.
/// A constructor under a TCOE: its row, its aux, the TUPLE of its fields, and its dimensions as CONS and NIL.
/// E3, at the FHCOM `h`.
/// E4, at the FCOE `h`.
/// G4, of the COE `v` along the lines `p` of parameters and `f` of indices.
/// G6, of the TCOE `v` at the FHCOM `h`.
/// G7, of the TCOE `v` at the FCOE `h`.
/// G8 at one with faces.
/// G8, of the TCOE `v` at a constructor with no face.
/// The node of this tag over the kids of `v` from `from` up to `to`.
/// The type of the TCOE `v`.
fn along(m: &mut M, t: T, lv: T, p: T) -> T {
fn back(m: &mut M, d: T, v: T, c: &Intro, y: T, t: T) -> T {
fn con_line(m: &mut M, d: T, v: T, c: &Intro) -> T {
fn here(m: &mut M, f: T) -> T {
fn motive_line(m: &mut M, d: T, x: T, e: T, indices: T, t: T) -> T {
fn move_fields(m: &mut M, v: T, c: &Intro, y: T) -> T {
fn move_index(m: &mut M, d: T, x: T, r: T, s: T, p: T, indices: T) -> T {
fn push_entries(m: &mut M, out: &mut Vec<T>, tuple: T, n: usize) {
fn stage(m: &mut M, v: T, c: &Intro, y: T) -> T {
fn stage_target(m: &mut M, v: T, c: &Intro, y: T) -> T {
fn tcoe(m: &mut M, x: T, r: T, s: T, p: T, indices: T, t: T) -> T {
pub fn coe_data(m: &mut M, d: T, x: T, v: T, p: T, f: T) -> T {
pub fn elim_fcoe(m: &mut M, d: T, x: T, e: T, h: T) -> T {
pub fn elim_fhcom(m: &mut M, g: &G, d: T, x: T, e: T, indices: T, h: T) -> T {
pub fn land(m: &mut M, d: T, v: T) -> T {
pub fn second(x: T) -> usize {
pub fn slice(m: &mut M, tag: u8, aux: u64, v: T, from: usize, to: usize) -> T {
pub fn tcoe_con(m: &mut M, d: T, v: T, c: &Intro) -> T {
pub fn tcoe_faces(m: &mut M, d: T, v: T, c: &Intro, face: T) -> T {
pub fn tcoe_fcoe(m: &mut M, d: T, v: T, h: T) -> T {
pub fn tcoe_fhcom(m: &mut M, d: T, v: T, h: T) -> T {
pub struct Intro {
use crate::line::*;
use crate::prelude::*;
use crate::{codes, decl, kan_type};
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
