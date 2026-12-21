// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules that go by the shape of a declaration, on the loader's tree.
//!
//! A boundary term is read into LIST nodes, whose aux is the tag of the former:
//! NONE [t]; BVAR [NAT field, [arguments]]; CON [NAT constructor, [boundary terms], [dimensions]]; LAM [NAT class, m];
//! HCOM [NAT sort, [indices], r, s, φ, N, b]; FCOE [NAT sort, [indices], r, s, m]; ABORT []; SPLIT [φ, m, ψ, m', NAT aux].
use crate::open_text::*;
use crate::prelude::*;
use crate::{data, decl, level};

/// Where a boundary term stands: in the declaration `d`, whose own levels are `lv`, at constructor `c`, with `under` variables
/// after the fields.
#[derive(Clone, Copy)]
pub struct Place {
    pub d: T,
    pub lv: T,
    pub c: usize,
    pub under: usize,
}

fn deeper(p: Place) -> Place {
    Place {
        d: p.d,
        lv: p.lv,
        c: p.c,
        under: p.under + 1,
    }
}

fn shaped(it: bool) {
    want(it, INVALID_SIGNATURE)
}

/// The number of the sort or constructor at the head, which is the declaration's own, at its levels and parameters.
fn own(m: &mut M, p: Place, t: T) -> usize {
    let h = data::head(t);
    shaped(aux(h) / PAIR == aux(p.d));
    let levels = level::put_in(m, none(), kid(h, 0));
    shaped(level::equal(levels, p.lv));
    shaped(data::count(t) >= decl::np(p.d));
    let all = decl::np(p.d) + decl::nf(decl::con(p.d, p.c)) + p.under;
    let mut i = 0;
    while i < decl::np(p.d) {
        i += 1;
        shaped(tag(kid(t, i)) == BVAR);
        shaped(aux(kid(t, i)) as usize + i == all);
    }
    (aux(h) % PAIR) as usize
}

/// The arguments of an application, but for the first `n`.
fn arguments(m: &mut M, t: T, n: usize) -> T {
    slice(m, LIST, 0, t, 1 + n, 1 + data::count(t))
}

/// [NAT sort, [indices]] of a sort of the declaration.
fn sort_parts(m: &mut M, p: Place, ty: T) -> Vec<T> {
    shaped(tag(data::head(ty)) == DATA);
    let k = own(m, p, ty);
    let indices = arguments(m, ty, decl::np(p.d));
    shaped(len(indices) == decl::ni(p.d, k));
    let mut out = buffer(m);
    out.push(number(m, k));
    out.push(indices);
    out
}

fn read_field(m: &mut M, p: Place, t: T, length: usize) -> T {
    let c = decl::con(p.d, p.c);
    let i = aux(data::head(t)) as usize;
    shaped(p.under <= i);
    shaped(i - p.under < decl::nf(c));
    let j = decl::nf(c) - 1 - (i - p.under);
    let args = arguments(m, t, 0);
    shaped(aux(decl::field(c, j)) != 0);
    shaped(len(kid(decl::field(c, j), 0)) == length + len(args));
    let j = number(m, j);
    mk2(m, LIST, BVAR as u64, j, args)
}

fn read_argument(m: &mut M, p: Place, t: T, field: T) -> T {
    if aux(field) == 0 {
        mk1(m, LIST, NONE as u64, t)
    } else {
        knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, len(kid(field, 0)), false)
    }
}

fn read_arguments(m: &mut M, p: Place, xs: T, c: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(xs) {
        out.push(read_argument(m, p, kid(xs, j), decl::field(c, j)));
        j += 1;
    }
    finish(m, LIST, 0, out)
}

fn read_con(m: &mut M, p: Place, k: usize, xs: T, rs: T) -> T {
    shaped(k < p.c);
    let c = decl::con(p.d, k);
    want(len(xs) == decl::nf(c), CONSTRUCTOR_ARITY);
    want(len(rs) == decl::dims(c), CONSTRUCTOR_ARITY);
    let args = read_arguments(m, p, xs, c);
    let k = number(m, k);
    mk3(m, LIST, CON as u64, k, args, rs)
}

fn read_path(m: &mut M, p: Place, t: T) -> T {
    let k = own(m, p, t);
    let first = decl::np(p.d) + decl::nf(decl::con(p.d, k));
    want(first < data::count(t), CONSTRUCTOR_ARITY);
    let xs = slice(m, LIST, 0, t, 1 + decl::np(p.d), 1 + first);
    let rs = arguments(m, t, first);
    read_con(m, p, k, xs, rs)
}

fn again(m: &mut M, p: Place, t: T, length: usize, tubes: bool) -> T {
    knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, length, tubes)
}

fn read_lam(m: &mut M, p: Place, t: T, length: usize) -> T {
    let class = mk0(m, NAT, aux(t));
    let body = again(m, deeper(p), kid(t, 0), length, false);
    mk2(m, LIST, LAM as u64, class, body)
}

fn read_tubes(m: &mut M, p: Place, t: T) -> T {
    if tag(t) == LAM {
        return read_lam(m, p, t, 0);
    }
    if tag(t) == ABORT {
        return mk0(m, LIST, ABORT as u64);
    }
    shaped(tag(t) == SPLIT);
    let a = again(m, p, kid(t, 1), 0, true);
    let b = again(m, p, kid(t, 3), 0, true);
    let x = mk0(m, NAT, aux(t));
    mk5(m, LIST, SPLIT as u64, kid(t, 0), a, kid(t, 2), b, x)
}

fn read_hcom(m: &mut M, p: Place, t: T) -> T {
    let mut out = sort_parts(m, p, kid(t, 2));
    out.push(kid(t, 0));
    out.push(kid(t, 1));
    out.push(kid(t, 3));
    out.push(again(m, p, kid(t, 4), 0, true));
    out.push(again(m, p, kid(t, 5), 0, false));
    finish(m, LIST, HCOM as u64, out)
}

fn read_fcoe(m: &mut M, p: Place, t: T) -> T {
    shaped(tag(kid(t, 2)) == LAM);
    let mut out = sort_parts(m, deeper(p), kid(kid(t, 2), 0));
    shaped(len(out[1]) != 0);
    out.push(kid(t, 0));
    out.push(kid(t, 1));
    out.push(again(m, p, kid(t, 3), 0, false));
    finish(m, LIST, FCOE as u64, out)
}

