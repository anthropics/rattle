





















            mk1(m, PROJ, label(rt, j), r)
            r
            return none();
        (mask(t) >> i) & 1 == 1
        assert!(former(v) == PI);
        aux(kid(kid(rt, 0), k))
        aux(rt) as usize
        base: none(),
        bind(e, x);
        g.draft
        globals::item(m, g, DATA, id)
        i < loose(t)
        if is_none(c) || tag(p) != TUPLE || len(p) != decl::np(d) {
        j += 1;
        j += 1;
        k += 1;
        k -= 1;
        k as u64
        kid(rt, 0)
        kid(rt, 1)
        len(kid(rt, 0))
        let c = point(g, d, ty, con);
        let d = declaration_of(m, g, ty);
        let p = expose(m, kid(ty, 1));
        let rest = inst(m, v, 1, x);
        let x = if may_name(t, k - 1 - j) {
        let x = mk1(m, PROJ, label(rt, j), r);
        lv,
        return at_kids(m, kid(ty, 0), decl::con_text(c), p, 0, len(p));
        return entry_slowly(m, rt, r, k);
        return none();
        return none();
        return none();
        return none();
        return none();
        return none();
        return rt;
        return ty;
        t = kid(t, 1);
        v = expose(m, rest);
        vals,
        want(con % PAIR < g.stage, INVALID_SIGNATURE)
        }
        } else {
        };
    !is_none(g.draft) && aux(g.draft) == id
    assert!(former(v) == PI);
    assert!(k < width(rt));
    assert!(tag(v) == RECTY);
    at_kids(m, kid(x, 0), decl::con_text(c), ty, 1, 1 + decl::np(d))
    bind(&mut e, a);
    bind_fields(m, &mut e, rt, r, t, k);
    c
    d
    decl::has_levels(c, decl::levels(r));
    decl::has_levels(v, decl::levels(d));
    decl::nf(decl::con(d, (con % PAIR) as usize))
    entry(m, rt, r, k)
    if aux(c) != aux(x) % PAIR {
    if aux(x) / PAIR != con / PAIR {
    if count(ty) != decl::np(r) {
    if i < 64 {
    if is_none(c) || count(ty) != decl::np(d) + decl::ni(d, decl::sort(c)) {
    if is_none(rt) {
    if is_none(t) {
    if is_open(g, con / PAIR) {
    if is_open(g, id) {
    if tag(c) != RECORD {
    if tag(rt) == RECTY {
    if tag(rt) == RECTY {
    if tag(rt) == RECTY {
    if tag(t) == PI { kid(t, 0) } else { none() }
    if tag(ty) == DATA1 {
    if tag(ty) == RECTY || tag(ty) == TUPLETY {
    if tag(v) == APP { kid(v, 0) } else { v }
    if tag(v) == APP { len(v) - 1 } else { 0 }
    if tag(x) != DATA || is_open(g, aux(x) / PAIR) {
    k
    leave(m, e);
    leave(m, e);
    leave(m, e);
    let c = decl::con(d, (con % PAIR) as usize);
    let c = head(ty);
    let c = point(g, d, x, con);
    let d = declaration(m, g, aux(v) / PAIR);
    let d = declaration(m, g, con / PAIR);
    let d = declaration_of(m, g, x);
    let e = Env {
    let k = position(rt, label);
    let mut e = empty(m, lv);
    let mut e = enter(m, telescope(rt));
    let mut j = 0;
    let mut j = 0;
    let mut k = 0;
    let mut v = expose(m, telescope(rt));
    let mut vals = buffer(m);
    let r = globals::item(m, g, RECORD, aux(c));
    let r = later(m, &e, t);
    let r = later(m, &e, t);
    let rt = record_type(m, g, cx, ty);
    let t = domain(text(telescope(rt)), k);
    let v = at_kids(m, kid(c, 0), decl::record_fields(r), ty, 1, 1 + decl::np(r));
    let v = expose(m, v);
    let v = later(m, &e, t);
    let x = head(ty);
    part(m, v, 0)
    push_kids(&mut vals, v, from, to);
    r
    r
    v
    v
    want(decl::dims(c) == 0, CONSTRUCTOR_ARITY);
    want(k < width(rt), UNKNOWN_FIELD);
    while j < k {
    while j < k {
    while k < width(rt) && label(rt, k) != l {
    while k > 0 && tag(t) == PI {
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
    } else {
    } else {
    } else {
    } else {
    } else {
    };
#[expect(unused_variables)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is read off a data or record declaration.
/// A text at these levels and at the kids of `v` from `from` up to `to`.
/// A text under one variable, at these levels and a value.
/// Binds the first `k` fields of `r`, but for those that `t` does not name.
/// For a CON's aux and a type in head form: `(x̄ : fields) → X p̄ ē` at the type's levels and parameters. It is written with just
/// How many arguments that has.
/// Its telescope: a chain of PI that ends in NIL.
/// one PI for each field. None if the type is not the constructor's sort.
/// The data declaration, for the functions of decl.rs.
/// The declaration is the one whose faces are being checked. It has no constants yet, so its DATA1 and PCON1 are head forms.
/// The domain number `k` of a text, if it is written with so many PI; else none.
/// The function of an application; anything else itself.
/// The number of fields of a CON's aux.
/// The number of fields of a RECTY or TUPLETY.
/// The place of the label; the width if it has none.
/// The RECTY or TUPLETY node that a type in head form is or unfolds to; else none.
/// The row of a point constructor of the sort that the DATA or DATA1 node names; else none.
/// The same of a DATA, PATHCON, DATA1, PCON1, FCOE or TCOE node, which has its number of levels.
/// The text may name this variable.
/// The type of field number `k` of `r : rt`.
/// The type of the field `label` of `r : ty`, with `ty` in head form; none if that is no record type.
fn bind_fields(m: &mut M, e: &mut Env, rt: T, r: T, t: T, k: usize) {
fn domain(mut t: T, mut k: usize) -> T {
fn entry_slowly(m: &mut M, rt: T, r: T, k: usize) -> T {
fn may_name(t: T, i: usize) -> bool {
fn point(g: &G, d: T, x: T, con: u64) -> T {
pub fn at_kids(m: &mut M, lv: T, t: T, v: T, from: usize, to: usize) -> T {
pub fn at_one(m: &mut M, lv: T, t: T, a: T) -> T {
pub fn con_fields(m: &mut M, g: &G, con: u64) -> usize {
pub fn con_type(m: &mut M, g: &G, ty: T, con: u64) -> T {
pub fn count(v: T) -> usize {
pub fn declaration(m: &mut M, g: &G, id: u64) -> T {
pub fn declaration_of(m: &mut M, g: &G, v: T) -> T {
pub fn entry(m: &mut M, rt: T, r: T, k: usize) -> T {
pub fn field_type(m: &mut M, g: &G, cx: T, ty: T, r: T, label: u64) -> T {
pub fn head(v: T) -> T {
pub fn is_open(g: &G, id: u64) -> bool {
pub fn label(rt: T, k: usize) -> u64 {
pub fn position(rt: T, l: u64) -> usize {
pub fn record_type(m: &mut M, g: &G, cx: T, ty: T) -> T {
pub fn telescope(rt: T) -> T {
pub fn width(rt: T) -> usize {
use crate::prelude::*;
use crate::{decl, globals};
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
