// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `coe` and `hcom`: which rule applies. The right sides are in kan_type.rs and kan_data.rs.
//! Composites nest deeply, so the way from `compute` to `hcom_plain` is inlined into one small frame.
use crate::kan_data::{Intro, second, slice};
use crate::line::*;
use crate::prelude::*;
use crate::{codes, cof, data, decl, kan_data, kan_type, native};

/// What stands in the table under COE.
pub fn texts(m: &mut M) -> T {
    codes::all(m)
}

/// `Equiv A B`.
pub fn equiv_type(m: &mut M, g: &G, a: T, b: T) -> T {
    let args = [a, b];
    kan_type::rule(m, g, codes::EQUIV, &args)
}

/// The type of an FCOE or a TCOE.
pub fn type_of(m: &mut M, g: &G, v: T) -> T {
    if tag(v) == FCOE {
        let indices = applied(m, kid(v, 4), kid(v, 3));
        return mk3(m, DATA1, aux(v), kid(v, 0), kid(v, 1), indices);
    }
    assert!(tag(v) == TCOE);
    let d = data::declaration_of(m, g, v);
    kan_data::land(m, d, v)
}

/// The head form of a line at the dimension named `z`.
fn generic(m: &mut M, g: &G, cx: T, l: T, z: u64) -> T {
    let i = dimension(m, z);
    let it = applied(m, l, i);
    knot::whnf(m, g, cx, it)
}

/// The declaration of a DATA at all its arguments; else none.
fn sort_of(m: &mut M, g: &G, ty: T) -> T {
    let x = data::head(ty);
    if tag(x) != DATA {
        return none();
    }
    assert!(!data::is_open(g, aux(x) / PAIR));
    let d = data::declaration_of(m, g, x);
    assert!(data::count(ty) == decl::np(d) + decl::ni(d, second(x)));
    d
}

fn params(m: &mut M, d: T, ty: T) -> T {
    slice(m, TUPLE, 0, ty, 1, 1 + decl::np(d))
}

fn indices(m: &mut M, d: T, ty: T) -> T {
    slice(m, TUPLE, 0, ty, 1 + decl::np(d), 1 + data::count(ty))
}

fn coe_declared(m: &mut M, g: &G, cx: T, v: T, z: u64, ty: T) -> T {
    let d = sort_of(m, g, ty);
    if is_none(d) {
        let rt = data::record_type(m, g, cx, ty);
        return if is_none(rt) {
            rt
        } else {
            kan_type::record(m, g, v, z, rt, none())
        };
    }
    if decl::is_closed(d) {
        return kid(v, 3);
    }
    let (p, f) = (params(m, d, ty), indices(m, d, ty));
    let (p, f) = (line(m, z, p), line(m, z, f));
    assert!(top(data::head(ty)) <= z);
    kan_data::coe_data(m, d, data::head(ty), v, p, f)
}

#[inline(never)]
fn coe(m: &mut M, g: &G, cx: T, v: T) -> T {
    let z = above(top(v), cx);
    let ty = generic(m, g, cx, kid(v, 2), z);
    if advice::cut(&m.adv) {
        none()
    } else if former(ty) == PI {
        kan_type::coe_pi(m, g, v, z, ty)
    } else if former(ty) == EXT {
        kan_type::coe_ext(m, g, v, z, ty)
    } else {
        match tag(ty) {
            UNIV => kid(v, 3),
            VTY => kan_type::coe_v(m, g, v, z, ty),
            FCOM => {
                let short = kan_type::coe_composed(m, cx, v, z, ty);
                if is_none(short) {
                    kan_type::coe_fcom(m, g, v, z, ty)
                } else {
                    short
                }
            }
            _ => coe_declared(m, g, cx, v, z, ty),
        }
    }
}

/// The wire's `fcoe`, whose parameters do not move.
#[inline(never)]
fn lcoe(m: &mut M, g: &G, cx: T, v: T) -> T {
    let z = above(top(v), cx);
    let ty = generic(m, g, cx, kid(v, 2), z);
    let d = sort_of(m, g, ty);
    if is_none(d) {
        return d;
    }
    let (x, p, f) = (data::head(ty), params(m, d, ty), indices(m, d, ty));
    let (p, f) = (line(m, z, p), line(m, z, f));
    let p = inst(m, p, 0, kid(v, 0));
    assert!(top(x) <= z);
    mk6(
        m,
        FCOE,
        aux(x),
        kid(x, 0),
        p,
        kid(v, 0),
        kid(v, 1),
        f,
        kid(v, 3),
    )
}

/// A head form, with a literal taken apart.
fn as_con(m: &mut M, g: &G, v: T) -> T {
    if native::is_literal(v) {
        native::peel(m, g, v)
    } else {
        v
    }
}

/// `cx` without its atoms about the names from `z` on. Under nested tubes a value is met on many faces that it does not name.
fn before(m: &mut M, cx: T, z: u64) -> T {
    if tag(cx) != CAND || top(cx) <= z {
        return cx;
    }
    advice::stack(&m.adv);
    let rest = before(m, kid(cx, 0), z);
    if top(kid(cx, 1)) > z {
        rest
    } else if tag(rest) == TOP && tag(kid(cx, 1)) == HELD {
        kid(cx, 1)
    } else {
        mk2(m, CAND, 0, rest, kid(cx, 1))
    }
}

fn ground_fields(m: &mut M, g: &G, cx: T, v: T) -> T {
    let (mut kids, mut k) = (buffer(m), 0);
    while k < len(v) {
        let x = knot::kan_ground(m, g, cx, kid(v, k));
        if is_none(x) {
            return x;
        }
        kids.push(x);
        k += 1;
    }
    finish(m, CON, aux(v), kids)
}

/// The value as a tree of constructors and numerals, or none.
pub fn ground(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    if tag(v) != CON {
        return if advice::kan::is_leaf(v) { v } else { none() };
    }
    if len(v) == 0 {
        return native::fold(m, g, v);
    }
    let cx = cof::narrow(cx, marks(v));
    let known = store::get(&m.memo, MEMO_GROUND, cx, v, none(), none());
    if !is_none(known) || advice::kan::not_ground(&mut m.adv, cx, v) {
        return known;
    }
    let w = ground_fields(m, g, cx, v);
    if is_none(w) {
        advice::kan::found_not_ground(&mut m.adv, cx, v);
        return w;
    }
    let w = native::fold(m, g, w);
    store::put(&mut m.memo, MEMO_GROUND, cx, v, none(), none(), w);
    w
}

/// The tube under a clause and at a new dimension: as a `ground` tree, or else in head form.
fn tube_at(m: &mut M, g: &G, clause: T, tube: T, whole: bool) -> T {
    let row = knot::opened(m, g, clause, tube);
    let cx = before(m, clause, top(row));
    let it = generic(m, g, cx, row, above(top(row), cx));
    if whole {
        ground(m, g, cx, it)
    } else {
        as_con(m, g, it)
    }
}

/// Under each of the clauses the tube is this `whole` tree, or else has this CON's constructor.
fn tubes_match(m: &mut M, g: &G, clauses: T, tube: T, like: T, whole: bool) -> bool {
    let mut k = 0;
    while k < len(clauses) {
        let it = tube_at(m, g, kid(clauses, k), tube, whole);
        if tag(it) != tag(like) || aux(it) != aux(like) {
            return false;
        }
        if whole && !same(it, like) && !(tag(it) == BIG && native::equal(it, like)) {
            return false;
        }
        k += 1;
    }
    true
}

/// The right side of G1.
#[inline(never)]
fn hcom_con(m: &mut M, g: &G, v: T, d: T, ty: T, cap: T) -> T {
    let (c, p, j) = (decl::con(d, second(cap)), params(m, d, ty), bvar(m, 0));
    let rt = data::at_one(m, kid(data::head(ty), 0), decl::fields_type(c), p);
    let (rt, tube) = (expose(m, rt), applied(m, kid(v, 4), j));
    let tube = mk1(m, UNCON, 0, tube);
    let (tube, b) = (dim_lam(m, tube), slice(m, TUPLE, 0, cap, 0, len(cap)));
    let inner = mk6(m, HCOM, 0, kid(v, 0), kid(v, 1), rt, kid(v, 3), tube, b);
    let fields = kan_type::record(m, g, inner, top(inner), rt, decl::com_marks(c));
    assert!(tag(fields) == TUPLE);
    slice(m, CON, aux(cap), fields, 0, len(fields))
}

/// A numeral, of a declaration whose successor has one recursive field that is composed by `hcom`.
fn is_numeral(d: T, v: T) -> bool {
    if tag(v) != NAT && tag(v) != BIG {
        return false;
    }
    let c = decl::con(d, 1);
    let (field, marks) = (decl::field(c, 0), decl::com_marks(c));
    decl::nf(c) == 1
        && aux(field) != 0
        && decl::is_simple(field)
        && len(marks) == 1
        && aux(kid(marks, 0)) == 0
}

fn fields_stay(m: &mut M, g: &G, cx: T, rt: T, marks: T, t: T) -> bool {
    let mut k = 0;
    while k < len(t) {
        if aux(kid(marks, k)) != 0 {
            return false;
        }
        let ty = data::entry(m, rt, t, k);
        let ty = knot::whnf(m, g, cx, ty);
        if !knot::kan_stays(m, g, cx, ty, kid(t, k)) {
            return false;
        }
        k += 1;
    }
    true
}

fn stays_anew(m: &mut M, g: &G, cx: T, ty: T, t: T) -> bool {
    if advice::tick(&mut m.adv, 1) {
        return false;
    }
    let d = sort_of(m, g, ty);
    if is_none(d) || !decl::is_plain(d) {
        return false;
    }
    if tag(t) != CON {
        return is_numeral(d, t);
    }
    let (c, p) = (decl::con(d, second(t)), params(m, d, ty));
    assert!(aux(t) / PAIR == aux(data::head(ty)) / PAIR && len(t) == decl::nf(c));
    let rt = data::at_one(m, kid(data::head(ty), 0), decl::fields_type(c), p);
    let rt = expose(m, rt);
    assert!(tag(rt) == TUPLETY);
    fields_stay(m, g, cx, rt, decl::com_marks(c), t)
}

/// If the cap and the tube of a composite in `ty` are the tree `t`, then G1 gives `t` in the end.
pub fn stays(m: &mut M, g: &G, cx: T, ty: T, t: T) -> bool {
    let cx = cof::narrow(cx, marks(ty));
    if !is_none(store::get(&m.memo, MEMO_STAYS, cx, ty, t, none())) {
        return true;
    }
    if !stays_anew(m, g, cx, ty, t) {
        return false;
    }
    store::put(&mut m.memo, MEMO_STAYS, cx, ty, t, none(), t);
    true
}

/// The tree that the cap and the tube are, if that is the composite; else none.
#[inline(never)]
fn hcom_ground(m: &mut M, g: &G, cx: T, v: T, ty: T, cap: T, clauses: T) -> T {
    if !advice::kan::begin_grounding(&mut m.adv, cap) {
        return none();
    }
    let t = ground(m, g, cx, cap);
    let found = !is_none(t)
        && top(t) == 0
        && stays(m, g, cx, ty, t)
        && tubes_match(m, g, clauses, kid(v, 4), t, true);
    advice::kan::end_grounding(&mut m.adv, cap, found);
    if found { t } else { none() }
}

/// G1.
#[inline(always)]
fn hcom_plain(m: &mut M, g: &G, cx: T, v: T, d: T, ty: T) -> T {
    let cap = knot::whnf(m, g, cx, kid(v, 5));
    let con = as_con(m, g, cap);
    if tag(con) != CON {
        return none();
    }
    assert!(aux(con) / PAIR == aux(data::head(ty)) / PAIR);
    let clauses = cof::clauses(m, cx, kid(v, 3));
    let t = hcom_ground(m, g, cx, v, ty, cap, clauses);
    if !is_none(t) {
        t
    } else if tubes_match(m, g, clauses, kid(v, 4), con, false) {
        hcom_con(m, g, v, d, ty, con)
    } else {
        none()
