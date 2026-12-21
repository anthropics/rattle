// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is read off a data or record declaration.
use crate::prelude::*;
use crate::{decl, globals};

/// The declaration is the one whose faces are being checked. It has no constants yet, so its DATA1 and PCON1 are head forms.
#[inline(always)]
pub fn is_open(g: &G, id: u64) -> bool {
    !is_none(g.draft) && aux(g.draft) == id
}

/// The data declaration, for the functions of decl.rs.
#[inline(always)]
pub fn declaration(m: &mut M, g: &G, id: u64) -> T {
    if is_open(g, id) {
        g.draft
    } else {
        globals::item(m, g, DATA, id)
    }
}

/// The same of a DATA, PATHCON, DATA1, PCON1, FCOE or TCOE node, which has its number of levels.
#[inline(always)]
pub fn declaration_of(m: &mut M, g: &G, v: T) -> T {
    let d = declaration(m, g, aux(v) / PAIR);
    decl::has_levels(v, decl::levels(d));
    d
}

/// The function of an application; anything else itself.
#[inline(always)]
pub fn head(v: T) -> T {
    if tag(v) == APP { kid(v, 0) } else { v }
}

/// How many arguments that has.
#[inline(always)]
pub fn count(v: T) -> usize {
    if tag(v) == APP { len(v) - 1 } else { 0 }
}

/// A text at these levels and at the kids of `v` from `from` up to `to`.
#[inline(always)]
pub fn at_kids(m: &mut M, lv: T, t: T, v: T, from: usize, to: usize) -> T {
    let mut vals = buffer(m);
    push_kids(&mut vals, v, from, to);
    let e = Env {
        vals,
        base: none(),
        lv,
    };
    let r = later(m, &e, t);
    leave(m, e);
    r
}

/// A text under one variable, at these levels and a value.
pub fn at_one(m: &mut M, lv: T, t: T, a: T) -> T {
    let mut e = empty(m, lv);
    bind(&mut e, a);
    let r = later(m, &e, t);
    leave(m, e);
    r
}

/// The RECTY or TUPLETY node that a type in head form is or unfolds to; else none.
#[expect(unused_variables)]
pub fn record_type(m: &mut M, g: &G, cx: T, ty: T) -> T {
    if tag(ty) == RECTY || tag(ty) == TUPLETY {
        return ty;
    }
    let c = head(ty);
    if tag(c) != RECORD {
        return none();
    }
    let r = globals::item(m, g, RECORD, aux(c));
    if count(ty) != decl::np(r) {
        return none();
    }
    decl::has_levels(c, decl::levels(r));
    let v = at_kids(m, kid(c, 0), decl::record_fields(r), ty, 1, 1 + decl::np(r));
    let v = expose(m, v);
    assert!(tag(v) == RECTY);
    v
}

/// The number of fields of a RECTY or TUPLETY.
#[inline(always)]
pub fn width(rt: T) -> usize {
    if tag(rt) == RECTY {
        len(kid(rt, 0))
    } else {
        aux(rt) as usize
    }
}

#[inline(always)]
pub fn label(rt: T, k: usize) -> u64 {
    if tag(rt) == RECTY {
        aux(kid(kid(rt, 0), k))
    } else {
        k as u64
    }
}

/// Its telescope: a chain of PI that ends in NIL.
#[inline(always)]
pub fn telescope(rt: T) -> T {
    if tag(rt) == RECTY {
        kid(rt, 1)
    } else {
        kid(rt, 0)
    }
}

/// The place of the label; the width if it has none.
pub fn position(rt: T, l: u64) -> usize {
    let mut k = 0;
    while k < width(rt) && label(rt, k) != l {
        k += 1;
