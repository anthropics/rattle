// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The right sides of the Kan operations at data, and of the eliminator on formal composites, as the proof's rules write them.
//!
//! Nothing here computes. `x` is a node that names the sort and its levels, and `d` the declaration.
use crate::line::*;
use crate::prelude::*;
use crate::{codes, decl, kan_type};

#[inline(always)]
pub fn second(x: T) -> usize {
    (aux(x) % PAIR) as usize
}

/// The node of this tag over the kids of `v` from `from` up to `to`.
#[inline(always)]
pub fn slice(m: &mut M, tag: u8, aux: u64, v: T, from: usize, to: usize) -> T {
    let mut kids = buffer(m);
    push_kids(&mut kids, v, from, to);
    finish(m, tag, aux, kids)
}

/// `f` at the innermost variable.
fn here(m: &mut M, f: T) -> T {
    let z = bvar(m, 0);
    applied(m, f, z)
}

/// `λ z.` a text under the tuple of parameters, along the line `p`.
fn along(m: &mut M, t: T, lv: T, p: T) -> T {
    let p = here(m, p);
    let body = mk3(m, WCLO, 0, t, lv, p);
    dim_lam(m, body)
}

fn move_index(m: &mut M, d: T, x: T, r: T, s: T, p: T, indices: T) -> T {
    let l = along(m, decl::index_type(d, second(x)), kid(x, 0), p);
    mk4(m, COE, 0, r, s, l, indices)
}

#[inline(always)]
fn tcoe(m: &mut M, x: T, r: T, s: T, p: T, indices: T, t: T) -> T {
    mk6(m, TCOE, aux(x), kid(x, 0), r, s, p, indices, t)
}

/// The type of the TCOE `v`.
pub fn land(m: &mut M, d: T, v: T) -> T {
    let (p, indices) = (
        applied(m, kid(v, 3), kid(v, 2)),
        move_index(m, d, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4)),
    );
    mk3(m, DATA1, aux(v), kid(v, 0), p, indices)
}

/// G4, of the COE `v` along the lines `p` of parameters and `f` of indices.
pub fn coe_data(m: &mut M, d: T, x: T, v: T, p: T, f: T) -> T {
    let (r, s) = (kid(v, 0), kid(v, 1));
    let start = applied(m, f, r);
    let t = tcoe(m, x, r, s, p, start, kid(v, 3));
    if decl::ni(d, second(x)) == 0 {
        return t;
    }
    let (z, indices) = (bvar(m, 0), here(m, f));
    let moved = move_index(m, d, x, z, s, p, indices);
    let (end, l) = (applied(m, p, s), dim_lam(m, moved));
    mk6(m, FCOE, aux(x), kid(x, 0), end, r, s, l, t)
}

/// G6, of the TCOE `v` at the FHCOM `h`.
pub fn tcoe_fhcom(m: &mut M, d: T, v: T, h: T) -> T {
    let tube = here(m, kid(h, 4));
    let tube = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), tube);
    let cap = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), kid(h, 5));
    let (ty, tube) = (land(m, d, v), dim_lam(m, tube));
    mk6(m, FHCOM, 0, kid(h, 0), kid(h, 1), ty, kid(h, 3), tube, cap)
}

/// G7, of the TCOE `v` at the FCOE `h`.
pub fn tcoe_fcoe(m: &mut M, d: T, v: T, h: T) -> T {
    let (r, s, p) = (kid(v, 1), kid(v, 2), kid(v, 3));
    let (indices, start, end) = (
        here(m, kid(h, 4)),
        applied(m, kid(h, 4), kid(h, 2)),
        applied(m, p, s),
    );
    let moved = move_index(m, d, v, r, s, p, indices);
    let (l, t) = (dim_lam(m, moved), tcoe(m, v, r, s, p, start, kid(h, 5)));
    mk6(m, FCOE, aux(v), kid(v, 0), end, kid(h, 2), kid(h, 3), l, t)
}

/// A constructor under a TCOE: its row, its aux, the TUPLE of its fields, and its dimensions as CONS and NIL.
pub struct Intro {
    pub row: T,
    pub con: u64,
    pub fields: T,
    pub dims: T,
}

fn move_fields(m: &mut M, v: T, c: &Intro, y: T) -> T {
    let l = along(m, decl::fields_type(c.row), kid(v, 0), kid(v, 3));
    mk4(m, COE, 0, kid(v, 1), y, l, c.fields)
}

fn stage(m: &mut M, v: T, c: &Intro, y: T) -> T {
    let fields = move_fields(m, v, c, y);
    if tag(c.dims) == NIL {
        return mk1(m, CON1, c.con, fields);
    }
    let p = applied(m, kid(v, 3), y);
    mk4(m, PCON1, c.con, kid(v, 0), p, fields, c.dims)
}

