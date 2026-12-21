// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of conversion: congruence and η. Their premises go back to `conv::eq`.
use crate::conv_base::*;
use crate::prelude::*;
use crate::{cof, conv_cube, data, decl, eval, native, type_of};

/// The head form of the type of `a` and `b`, or none.
pub fn made(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> T {
    let found = if tag(ty) == HOW {
        knot::type_of(m, g, cx, kid(ty, 0))
    } else if !is_none(ty) {
        ty
    } else {
        knot::type_of(m, g, cx, if advice::conv::is_neutral(a) { a } else { b })
    };
    if is_none(found) {
        return found;
    }
    knot::whnf(m, g, cx, found)
}

// η.

/// The domain of a Π, exposed if it is [φ].
fn domain(m: &mut M, pi: T) -> T {
    let dom = part(m, pi, 0);
    if former(dom) == PRF {
        expose(m, dom)
    } else {
        dom
    }
}

fn eta_pi(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let dom = domain(m, ty);
    if tag(dom) == PRF {
        let x = mk0(m, STAR, 0);
        let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
        return under(m, g, cx, kid(dom, 0), given(cod), p, q);
    }
    let x = fresh(m, cx, dom, ty, a, b);
    let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
    knot::eq(m, g, cx, given(cod), p, q)
}

fn eta_ext(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let z = fresh_dim(m, cx, ty, a, b);
    let (family, p, q) = (
        inst(m, ty, 0, z),
        mk2(m, EAPP, 0, a, z),
        mk2(m, EAPP, 0, b, z),
    );
    knot::eq(m, g, cx, given(family), p, q)
}

fn eta_sub(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if cof::holds(m, cx, kid(ty, 1)) {
        return true;
    }
    let (p, q) = (mk1(m, OUTS, 0, a), mk1(m, OUTS, 0, b));
    knot::eq(m, g, cx, given(kid(ty, 0)), p, q)
}

fn eta_field(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T, k: usize) -> bool {
    let l = data::label(rt, k);
    let (p, q) = (mk1(m, PROJ, l, a), mk1(m, PROJ, l, b));
    let (x, y) = (knot::opened(m, g, cx, p), knot::opened(m, g, cx, q));
    let ty = if advice::conv::needs_type(x, y) {
        given(data::entry(m, rt, a, k))
    } else {
        none()
    };
    knot::eq_opened(m, g, cx, ty, x, y)
}

fn eta_record(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T) -> bool {
    let mut k = 0;
    while k < data::width(rt) {
        if !eta_field(m, g, cx, rt, a, b, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// A type in head form as a Π, an extension type, a subtype or a record type; else none.
fn negative(m: &mut M, g: &G, cx: T, ty: T) -> T {
    if former(ty) == PI || former(ty) == EXT || tag(ty) == SUB {
        ty
    } else {
        data::record_type(m, g, cx, ty)
    }
}

/// A type in head form is a sort of a declaration with no constructor and no index (E5).
fn is_empty(m: &mut M, g: &G, ty: T) -> bool {
    let x = data::head(ty);
    if tag(x) != DATA || data::is_open(g, aux(x) / PAIR) {
        return false;
    }
    let d = data::declaration_of(m, g, x);
    decl::nc(d) == 0
        && decl::is_plain(d)
        && data::count(ty) == decl::np(d) + decl::ni(d, (aux(x) % PAIR) as usize)
}

/// The rules that go by the type, which is in head form.
#[inline(never)]
pub fn eta(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if tag(ty) == VTY || tag(ty) == FCOM {
        return conv_cube::eta(m, g, cx, ty, a, b);
    }
    if is_empty(m, g, ty) {
        return true;
    }
    let ty = negative(m, g, cx, ty);
    if former(ty) == PI {
        eta_pi(m, g, cx, ty, a, b)
    } else if former(ty) == EXT {
        eta_ext(m, g, cx, ty, a, b)
    } else if tag(ty) == SUB {
        eta_sub(m, g, cx, ty, a, b)
    } else {
        is_record_type(ty) && eta_record(m, g, cx, ty, a, b)
    }
}

/// Two variables of the type are equal, so any two elements are.
#[inline(never)]
pub fn one_element(m: &mut M, g: &G, cx: T, ty: T) -> bool {
    if is_empty(m, g, ty) {
        return true;
    }
    let ty = negative(m, g, cx, ty);
    if is_none(ty) {
        return false;
    }
    let x = fresh(m, cx, ty, ty, ty, ty);
    let y = fresh(m, cx, ty, x, x, x);
    knot::eq_opened(m, g, cx, none(), x, y)
}

// Arguments and fields. A type is made only for two that may both be introductions.

/// The type of kid `k` of an application, or none.
#[inline(never)]
fn argument_type(m: &mut M, g: &G, cx: T, a: T, k: usize) -> T {
    let pi = knot::type_of(m, g, cx, kid(a, 0));
    if is_none(pi) {
        return pi;
    }
    let rest = type_of::along(m, g, cx, pi, a, 1, k);
    if is_none(rest) {
        return rest;
    }
    let rest = knot::whnf(m, g, cx, rest);
    if former(rest) == PI {
        given(part(m, rest, 0))
    } else {
        none()
    }
}

/// The types of the fields of a CON or a REC of the type `ty`, as the domains of a chain of PI; or none.
fn field_types(m: &mut M, g: &G, cx: T, ty: T, a: T) -> T {
    let of = made(m, g, cx, ty, a, a);
    if is_none(of) {
        of
    } else if tag(a) == CON {
        data::con_type(m, g, of, aux(a))
    } else {
        let rt = data::record_type(m, g, cx, of);
        if is_none(rt) { rt } else { data::telescope(rt) }
    }
}

/// The domain of such a chain that comes after the kids of `a` from `j` up to `k`.
fn domain_after(m: &mut M, chain: T, a: T, mut j: usize, k: usize) -> T {
    let mut e = enter(m, chain);
    let mut t = text(chain);
    while tag(t) != PI || j != k {
        if tag(t) == PI {
            bind(&mut e, kid(a, j));
            t = kid(t, 1);
            j += 1;
        } else {
            let rest = later(m, &e, t);
            let pi = expose(m, rest);
            assert!(former(pi) == PI);
            e = enter(m, pi);
            t = text(pi);
        }
    }
    let dom = later(m, &e, kid(t, 0));
    leave(m, e);
    dom
}

/// The type of kid `k` of a CON or a REC of the type `ty`, or of an application; or none.
#[inline(never)]
fn kid_type(m: &mut M, g: &G, cx: T, ty: T, a: T, from: usize, k: usize) -> T {
    if tag(a) != CON && tag(a) != REC {
        return argument_type(m, g, cx, a, k);
    }
    let chain = field_types(m, g, cx, ty, a);
    if is_none(chain) {
        return chain;
    }
    given(domain_after(m, chain, a, from, k))
}

/// Kid `k` of each side, opened, and their type.
#[inline(always)]
fn opened_kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> (T, T, T) {
    let (x, y) = (
        knot::opened(m, g, cx, kid(a, k)),
        knot::opened(m, g, cx, kid(b, k)),
    );
    let of = if advice::conv::needs_type(x, y) {
        kid_type(m, g, cx, ty, a, from, k)
    } else {
        none()
    };
    (x, y, of)
}

#[inline(always)]
fn one_kid(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> bool {
    if same(kid(a, k), kid(b, k)) {
        return true;
    }
    let (x, y, of) = opened_kids(m, g, cx, ty, a, b, from, k);
    advice::conv::at_kid(&mut m.adv, a, k);
    knot::eq_opened(m, g, cx, of, x, y)
}

/// The kids from `from` on, but for `skip`.
fn kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, skip: usize) -> bool {
    let mut k = from;
    while k < len(a) {
        if k != skip && !one_kid(m, g, cx, ty, a, b, from, k) {
            return false;
        }
        k += 1;
    }
    true
}

// Neutrals.

/// It is written as eliminations of a variable or a constant, so it has one type.
fn infers(mut t: T) -> bool {
    while tag(t) == APP || tag(t) == CASES || tag(t) == PROJ || is_closure(t) {
