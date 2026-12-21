













            assert!(j >= from);
            kids.push(knot::abstracted(m, z, k + binds(tag(v), j), x));
            kids.push(x);
        0
        0
        1
        1
        2
        2
        3
        abstract_kids(m, z, k, v)
        abstract_text(m, z, k, v)
        assert!(aux(v) == z);
        base: v,
        i += 1;
        i += 1;
        i += 1;
        i -= 1;
        if top(x) <= z {
        j += 1;
        kids.push(knot::abstracted(m, z, k, lookup(&e, i)));
        kids.push(vals[i]);
        let from = stack.len() - (w % 256) as usize;
        let kids = tail(m, &stack, from);
        let w = code[i];
        let x = kid(v, j);
        lv: kid(v, 1),
        out.push(all[i]);
        return abstract_kids(m, z, k, v);
        return index;
        return known;
        return v;
        stack.push(finish(m, (w / 65536) as u8, (w / 256 % 256) as u64, kids));
        stack.truncate(from);
        vals: Vec::new(),
        }
        } else {
    advice::tick(&mut m.adv, 1);
    assert!(closed(it));
    assert!(tag(v) != BVAR);
    assert!(top(e.lv) <= z && closed(e.lv));
    finish(m, tag(v), aux(v), kids)
    finish(m, WCLO, 0, kids)
    finish(m, WCLO, 0, kids)
    fvar(m, z, ty)
    if !is_closure(v) && weight(v) <= 24 {
    if !is_none(known) {
    if k >= BINDERS && j >= first { 1 } else { 0 }
    if tag(v) == FVAR {
    if tag(v) == WCLO && aux(v) != 0 {
    if top(v) <= z {
    it
    kids.push(bvar(m, k));
    kids.push(e.lv);
    kids.push(knot::abstracted(m, z, n, kid(v, 0)));
    kids.push(lv);
    kids.push(t);
    let (mut kids, from) = (buffer(m), fixed(v));
    let (mut kids, n) = (buffer(m), loose(kid(v, 0)));
    let body = abstracted(m, z, 0, v);
    let e = Env {
    let first = if k == PI || k == LAMP {
    let index = bvar(m, k);
    let it = dim_lam(m, body);
    let known = get(&m.memo, MEMO_ABSTRACT, name, v, index, none());
    let mut i = 0;
    let mut i = 0;
    let mut i = vals.len();
    let mut j = 0;
    let mut kids = buffer(m);
    let mut out = buffer(m);
    let mut stack = Vec::new();
    let name = mk0(m, NAT, z);
    let ty = mk0(m, DIMT, 0);
    let w = if is_closure(v) && top(kid(v, 0)) > z {
    mk0(m, BVAR, i as u64)
    mk1(m, LAM, DIMT as u64, body)
    mk2(m, APP, 0, f, a)
    out
    put(&mut m.memo, MEMO_ABSTRACT, name, v, index, none(), w);
    release(m, vals);
    stack[0]
    w
    while i < all.len() {
    while i < code.len() {
    while i < n {
    while i > 0 {
    while j < len(v) {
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
    } else if is_closure(v) {
    } else if k == LET {
    } else if tag(v) >= STATIC && tag(v) < BINDERS {
    } else {
    } else {
    } else {
    };
    };
    };
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lines: a value in which a fresh dimension occurs, made a function of it. And other trees that are built with loose variables.
/// `v` with the index `k` for the name `z`, which is the greatest in it.
/// `λ z. v`.
/// How many kids at the front are no terms of the node's own scope.
/// Of a closure in whose text the dimension occurs: the text gets one more variable.
/// The dimension of this name.
/// The entries from `i` on.
/// The text `t` at these levels, with `vals` for its variables, the last at index 0. They need not be closed.
/// The tree that these words spell, kids first: each has a tag, an aux and the number of kids, a byte for each.
fn abstract_kids(m: &mut M, z: u64, k: usize, v: T) -> T {
fn abstract_text(m: &mut M, z: u64, k: usize, v: T) -> T {
fn binds(k: u8, j: usize) -> usize {
fn fixed(v: T) -> usize {
pub fn abstracted(m: &mut M, z: u64, k: usize, v: T) -> T {
pub fn applied(m: &mut M, f: T, a: T) -> T {
pub fn build(m: &mut M, code: &[u32]) -> T {
pub fn bvar(m: &mut M, i: usize) -> T {
pub fn dim_lam(m: &mut M, body: T) -> T {
pub fn dimension(m: &mut M, z: u64) -> T {
pub fn line(m: &mut M, z: u64, v: T) -> T {
pub fn substituted(m: &mut M, t: T, lv: T, vals: Vec<T>) -> T {
pub fn tail(m: &mut M, all: &[T], mut i: usize) -> Vec<T> {
use crate::prelude::*;
use store::{get, put};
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
