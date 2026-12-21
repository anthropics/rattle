// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The right sides of `coe` and `hcom` at Π, records, extension types, V and composites.
//!
//! `v` is the COE or HCOM, and `ty` its type in head form: of a COE, at the dimension named `z`, which is above all in `v`.
use crate::line::*;
use crate::prelude::*;
use crate::{codes, cof, data, globals};

#[inline(always)]
fn rule_text(g: &G, rule: usize) -> T {
    kid(globals::find(g, COE, 0), rule)
}

/// A text of codes.rs at its arguments.
pub fn rule(m: &mut M, g: &G, rule: usize, args: &[T]) -> T {
    let t = rule_text(g, rule);
    let e = Env {
        vals: tail(m, args, 0),
        base: none(),
        lv: none(),
    };
    let v = later(m, &e, t);
    leave(m, e);
    v
}

/// The codomain of a Π, as a function.
fn family(m: &mut M, pi: T) -> T {
    let e = enter(m, pi);
    let t = mk1(m, LAM, 0, kid(text(pi), 1));
    let f = later(m, &e, t);
    leave(m, e);
    f
}

pub fn coe_pi(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let (a, b) = (part(m, ty, 0), family(m, ty));
    let args = [
        kid(v, 0),
        kid(v, 1),
        line(m, z, a),
        line(m, z, b),
        kid(v, 3),
    ];
    rule(m, g, codes::COE_PI, &args)
}

pub fn hcom_pi(m: &mut M, g: &G, v: T, ty: T) -> T {
    let args = [
        kid(v, 0),
        kid(v, 1),
        family(m, ty),
        kid(v, 3),
        kid(v, 4),
        kid(v, 5),
    ];
    rule(m, g, codes::HCOM_PI, &args)
}

// Records.

/// The field `label` of `v`, along the line `l` as far as `s`.
fn field(m: &mut M, g: &G, v: T, by_com: bool, label: u64, l: T, s: T) -> T {
    if tag(v) == COE {
        let t = mk1(m, PROJ, label, kid(v, 3));
        return mk4(m, COE, 0, kid(v, 0), s, l, t);
    }
    let j = bvar(m, 0);
    let tube = applied(m, kid(v, 4), j);
    let tube = mk1(m, PROJ, label, tube);
    let (tube, cap) = (dim_lam(m, tube), mk1(m, PROJ, label, kid(v, 5)));
    if by_com {
        let args = [kid(v, 0), s, l, kid(v, 3), tube, cap];
        rule(m, g, codes::COM, &args)
    } else {
        let a = applied(m, l, s);
        mk6(m, HCOM, 0, kid(v, 0), s, a, kid(v, 3), tube, cap)
    }
}

#[inline(always)]
fn marked(marks: T, k: usize) -> bool {
    k >= len(marks) || aux(kid(marks, k)) != 0
}

fn fields(
    m: &mut M,
    g: &G,
    v: T,
    z: u64,
    ty: T,
    marks: T,
    mut tele: T,
    n: usize,
    mut out: Vec<T>,
) -> Vec<T> {
    let w = dimension(m, z);
    let mut k = 0;
    while k < n {
        advice::tick(&mut m.adv, 1);
        let pi = expose(m, tele);
        assert!(former(pi) == PI);
        let a = part(m, pi, 0);
        let l = line(m, z, a);
        out.push(field(
            m,
            g,
            v,
            marked(marks, k),
            data::label(ty, k),
            l,
            kid(v, 1),
        ));
        let filler = field(m, g, v, marked(marks, k), data::label(ty, k), l, w);
        tele = inst(m, pi, 1, filler);
        k += 1;
    }
    out
}

/// Of a COE or an HCOM, at a RECTY or a TUPLETY. `marks`: a LIST that says which fields are composed by `com`, as are all past it.
pub fn record(m: &mut M, g: &G, v: T, z: u64, ty: T, marks: T) -> T {
    let mut out = buffer(m);
    let it = if tag(ty) == RECTY {
        out.push(kid(ty, 0));
        let out = fields(m, g, v, z, ty, marks, kid(ty, 1), len(kid(ty, 0)), out);
        finish(m, REC, 0, out)
    } else {
        assert!(tag(ty) == TUPLETY);
        let out = fields(m, g, v, z, ty, marks, kid(ty, 0), aux(ty) as usize, out);
        finish(m, TUPLE, 0, out)
    };
    assert!(top(it) <= z);
    it
}

// Extension types.

/// Kid `which` of the innermost of the `k + 1` binders of an extension type, with its dimensions at the indices from `base` on.
fn under_dims(m: &mut M, ty: T, k: usize, which: usize, base: usize) -> T {
    advice::stack(&m.adv);
    assert!(former(ty) == EXT && aux(text(ty)) == k as u64);
    let name = top(ty);
    let i = dimension(m, name);
    let x = inst(m, ty, if k == 0 { which } else { 0 }, i);
    let x = expose(m, x);
    let x = if k == 0 {
        x
    } else {
        under_dims(m, x, k - 1, which, base)
    };
    abstracted(m, name, base + k, x)
}

/// `e` at the `n` indices from `base` on.
fn at_dims(m: &mut M, mut e: T, mut n: usize, base: usize) -> T {
    while n > 0 {
        n -= 1;
        let i = bvar(m, base + n);
        e = mk2(m, EAPP, 0, e, i);
    }
    e
}

fn cube(m: &mut M, mut body: T, mut n: usize) -> T {
    while n > 0 {
        n -= 1;
        body = mk1(m, ELAM, 0, body);
    }
    assert!(closed(body));
    body
}

/// `λ z.` kid `which`, under the dimensions.
fn ext_line(m: &mut M, z: u64, ty: T, k: usize, which: usize) -> T {
    let x = under_dims(m, ty, k, which, 1);
    let x = abstracted(m, z, 0, x);
    dim_lam(m, x)
}

pub fn coe_ext(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let k = aux(text(ty)) as usize;
    let (l, phi, e) = (
        ext_line(m, z, ty, k, 0),
        under_dims(m, ty, k, 1, 0),
        at_dims(m, kid(v, 3), k + 1, 0),
    );
    if tag(phi) == BOT {
        let body = mk4(m, COE, 0, kid(v, 0), kid(v, 1), l, e);
        return cube(m, body, k + 1);
    }
    assert!(top(phi) <= z && tag(phi) >= TOP && tag(phi) <= COR);
    let args = [kid(v, 0), kid(v, 1), l, phi, ext_line(m, z, ty, k, 2), e];
    let (t, args) = (rule_text(g, codes::COM), tail(m, &args, 0));
    let body = substituted(m, t, none(), args);
    cube(m, body, k + 1)
}

pub fn hcom_ext(m: &mut M, v: T, ty: T) -> T {
    let k = aux(text(ty)) as usize;
