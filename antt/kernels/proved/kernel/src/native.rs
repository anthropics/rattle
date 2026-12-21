// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literals, and the operations on them. bind.rs has checked that each bound definition computes its operation.
use crate::numeral::*;
use crate::prelude::*;
use crate::{chars, data, globals};

/// NAT, BIG, CHAR or STR.
#[inline(always)]
pub fn is_literal(v: T) -> bool {
    tag(v) == NAT || tag(v) == BIG || tag(v) == CHAR || tag(v) == STR
}

/// The aux of the first constructor of an extension's sort, which is bound.
#[inline(always)]
pub fn first(g: &G, ext: u64) -> u64 {
    let row = globals::find(g, NAT, ext);
    want(!is_none(row), INVALID_LITERAL);
    aux(row) * PAIR
}

fn peel_numeral(m: &mut M, g: &G, v: T) -> T {
    if is_below(m, v, 1) {
        return mk0(m, CON, first(g, EXT_NAT));
    }
    let less = with_word(m, OP_SUB, v, 1);
    mk1(m, CON, first(g, EXT_NAT) + 1, less)
}

pub fn unit(m: &mut M) -> T {
    let labels = mk0(m, LIST, 0);
    mk1(m, REC, 0, labels)
}

/// The CON that a literal is.
pub fn peel(m: &mut M, g: &G, v: T) -> T {
    if is_numeral(v) {
        return peel_numeral(m, g, v);
    }
    if tag(v) == CHAR {
        let n = mk0(m, NAT, aux(v));
        let proof = unit(m);
        return mk2(m, CON, first(g, EXT_CHAR), n, proof);
    }
    assert!(tag(v) == STR);
    let list = kid(v, 0);
    if aux(v) >= len(list) as u64 {
        return mk0(m, CON, first(g, EXT_STRING));
    }
    let c = mk0(m, CHAR, aux(kid(list, aux(v) as usize)));
    let rest = mk1(m, STR, aux(v) + 1, list);
    mk2(m, CON, first(g, EXT_STRING) + 1, c, rest)
}

/// The aux of the CON that a CON or a literal is, whose fields are pushed.
#[inline(always)]
pub fn take_apart(m: &mut M, g: &G, v: T, out: &mut Vec<T>) -> u64 {
    if tag(v) == NAT && aux(v) > 0 {
        out.push(mk0(m, NAT, aux(v) - 1));
        return first(g, EXT_NAT) + 1;
    }
    let con = if tag(v) == CON { v } else { peel(m, g, v) };
    assert!(tag(con) == CON);
    push_kids(out, con, 0, len(con));
    aux(con)
}

/// The NAT that a CON is, if it is `zero`, or `suc` of a NAT; else the CON.
#[inline(always)]
pub fn fold(m: &mut M, g: &G, v: T) -> T {
    let row = globals::find(g, NAT, EXT_NAT);
    if is_none(row) || tag(v) != CON {
        v
    } else if aux(v) == aux(row) * PAIR && len(v) == 0 {
        mk0(m, NAT, 0)
    } else if aux(v) == aux(row) * PAIR + 1 && len(v) == 1 && tag(kid(v, 0)) == NAT {
        with_word(m, OP_ADD, kid(v, 0), 1)
    } else {
        v
    }
}

/// The CON with this aux and one field; a numeral if it is `suc` of one.
#[inline(always)]
pub fn successor(m: &mut M, g: &G, con: u64, v: T) -> T {
    if is_numeral(v) && con == first(g, EXT_NAT) + 1 {
        with_word(m, OP_ADD, v, 1)
    } else {
        mk1(m, CON, con, v)
    }
}

fn equal_from(a: T, mut i: usize, b: T, mut j: usize) -> bool {
    while i < len(a) {
        if j >= len(b) || aux(kid(a, i)) != aux(kid(b, j)) {
            return false;
        }
        i += 1;
        j += 1;
    }
    j >= len(b)
}

/// Two literals.
pub fn equal(a: T, b: T) -> bool {
    if tag(a) != tag(b) {
        return false;
    }
    match tag(a) {
        NAT | CHAR => aux(a) == aux(b),
        BIG => equal_from(kid(a, 0), 0, kid(b, 0), 0),
        STR => equal_from(kid(a, 0), aux(a) as usize, kid(b, 0), aux(b) as usize),
        _ => false,
    }
}

fn scalars(v: T) -> Vec<u64> {
    let mut s = Vec::new();
    push_numbers(&mut s, kid(v, 0), aux(v) as usize);
    chars::all_scalar(&s);
    s
}

fn string(m: &mut M, s: &Vec<u64>) -> T {
    let list = list_of(m, s);
    mk1(m, STR, 0, list)
}

fn sort(m: &mut M, g: &G, ext: u64) -> T {
    advice::native::met(&mut m.adv, ext);
    let levels = mk0(m, LIST, 0);
    mk1(m, DATA, first(g, ext), levels)
}

/// The type of a literal that is written, which is checked.
#[expect(unused_variables)]
pub fn infer(m: &mut M, g: &G, cx: T, v: T) -> T {
    if is_numeral(v) {
        sort(m, g, EXT_NAT)
    } else if tag(v) == CHAR {
        want(chars::is_scalar(aux(v)), INVALID_LITERAL);
        sort(m, g, EXT_CHAR)
    } else {
        assert!(tag(v) == STR);
        scalars(v);
        sort(m, g, EXT_STRING)
    }
}

/// The head form, or the numeral that it was found to be.
fn recall(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    let known = store::get(&m.memo, MEMO_NUMERAL, cx, v, none(), none());
    if is_none(known) { v } else { known }
}

/// Down a run of `suc`, which are pushed: the numeral at its end, or none.
fn descend(m: &mut M, g: &G, cx: T, mut v: T, sucs: &mut Vec<T>) -> T {
    let zero = first(g, EXT_NAT);
    loop {
        v = recall(m, g, cx, v);
        if is_numeral(v) {
            return v;
        }
        if tag(v) != CON || advice::tick(&mut m.adv, 1) {
            return none();
        }
        if aux(v) == zero && len(v) == 0 {
            return mk0(m, NAT, 0);
        }
        if aux(v) != zero + 1 || len(v) != 1 {
            return none();
        }
        sucs.push(v);
        v = kid(v, 0);
    }
}

/// Up again. Some of a long run are remembered, so that it is not gone through twice.
fn ascend(m: &mut M, cx: T, sucs: &Vec<T>, mut n: T) -> T {
    let mut i = sucs.len();
    while i > 0 {
        i -= 1;
        n = with_word(m, OP_ADD, n, 1);
        let link = sucs[i];
        if i % 16 == 4 {
            store::put(&mut m.memo, MEMO_NUMERAL, cx, link, none(), none(), n);
        }
    }
    n
}

/// The numeral that a value computes to, or none.
fn as_numeral(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    if is_numeral(v) {
        return v;
    }
    if tag(v) != CON {
        return none();
    }
    let mut sucs = buffer(m);
    let end = descend(m, g, cx, v, &mut sucs);
    let n = if is_none(end) {
        end
    } else {
        ascend(m, cx, &sucs, end)
    };
    release(m, sucs);
    n
}

/// Its type is seen to be a record type with no field.
fn has_no_field(m: &mut M, g: &G, cx: T, p: T) -> bool {
    let ty = knot::type_of(m, g, cx, p);
    if is_none(ty) {
        return false;
    }
    let ty = knot::whnf(m, g, cx, ty);
    let ty = data::record_type(m, g, cx, ty);
    tag(ty) == RECTY && len(kid(ty, 0)) == 0
}

/// It is the record with no field.
fn is_unit(m: &mut M, g: &G, cx: T, p: T) -> bool {
    let p = knot::whnf(m, g, cx, p);
    if tag(p) == REC {
        len(p) == 1 && len(kid(p, 0)) == 0
    } else {
        has_no_field(m, g, cx, p)
    }
}

/// The CHAR that a value computes to, or none.
fn as_char(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    if tag(v) == CHAR {
        return v;
    }
    if tag(v) != CON || aux(v) != first(g, EXT_CHAR) || len(v) != 2 {
        return none();
    }
    let n = as_numeral(m, g, cx, kid(v, 0));
    if tag(n) == NAT && chars::is_scalar(aux(n)) && is_unit(m, g, cx, kid(v, 1)) {
        mk0(m, CHAR, aux(n))
    } else {
        none()
    }
}

fn gather(m: &mut M, g: &G, cx: T, mut v: T, s: &mut Vec<u64>) -> bool {
    let nil = first(g, EXT_STRING);
