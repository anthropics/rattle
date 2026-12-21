




















            constant: 0,
            i += 2;
            kids.push(mk0(m, NAT, sum.offsets[p] - 1));
            kids.push(mk0(m, PARAM, p as u64));
            offsets: Vec::new(),
        &Sum {
        add_instance(&mut sum, lv, l)
        add_level(&mut sum, l, 0)
        add_level(sum, kid(lv, param(l, i)), aux(kid(l, i + 1)));
        add_param(sum, param(l, i), aux(kid(l, i + 1)) + k);
        constant: 0,
        constant: 0,
        constant: 0,
        i += 1;
        i += 1;
        i += 2;
        i += 2;
        if param(a, i) == param(b, j) && aux(kid(a, i + 1)) <= aux(kid(b, j + 1)) {
        if sum.offsets[p] != 0 {
        instances(m, lv, ls)
        j += 2;
        kid(lv, param(l, 0))
        kids.push(one_instance(m, lv, kid(ls, i)));
        m,
        mk0(m, LEVEL, aux(l))
        mk0(m, LIST, 0)
        normal(m, lv, l)
        offsets: Vec::new(),
        offsets: Vec::new(),
        offsets: Vec::new(),
        p += 1;
        return known;
        return u;
        return v;
        sum.constant = n;
        sum.offsets.push(0);
        sum.offsets[p] = more;
        }
        }
        },
    )
    add_constant(sum, aux(l) + k);
    add_constant(sum, aux(l));
    add_constant(sum, k)
    add_level(&mut sum, kid(kid(u, 0), 0), 0);
    add_level(&mut sum, kid(kid(u, 0), 0), 1);
    add_level(&mut sum, kid(kid(v, 0), 0), 0);
    advice::tick(&mut m.adv, sum.offsets.len() as u64);
    assert!(tag(kid(l, i)) == PARAM);
    aux(kid(l, i)) as usize
    constant: u64,
    finish(m, LEVEL, sum.constant, kids)
    finish(m, LIST, 0, kids)
    i >= len(a)
    i >= len(a) && aux(a) <= aux(b)
    if !is_none(known) {
    if fits(u, v) {
    if fits(v, u) {
    if is_none(lv) {
    if len(l) == 0 {
    if len(ls) == 0 {
    if sum.constant < n {
    if sum.offsets[p] < more {
    let known = get(&m.memo, MEMO_LEVELS, lv, ls, none(), none());
    let l = written(m, sum);
    let ls = mk1(m, LIST, 0, l);
    let more = k + 1;
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut j = 0;
    let mut kids = buffer(m);
    let mut kids = buffer(m);
    let mut p = 0;
    let mut sum = Sum {
    let mut sum = Sum {
    let mut sum = Sum {
    let r = normals(m, lv, ls);
    mk1(m, UNIV, 0, ls)
    offsets: Vec<u64>,
    put(&mut m.memo, MEMO_LEVELS, lv, ls, none(), none(), r);
    r
    same(a, b) || len(a) == len(b) && each_equal(a, b)
    same(u, v) || at_most(kid(kid(u, 0), 0), kid(kid(v, 0), 0))
    universe_of(
    universe_of(m, &sum)
    universe_of(m, &sum)
    while i < len(a) && at_most(kid(a, i), kid(b, i)) && at_most(kid(b, i), kid(a, i)) {
    while i < len(a) && j < len(b) {
    while i < len(l) {
    while i < len(l) {
    while i < len(ls) {
    while p < sum.offsets.len() {
    while sum.offsets.len() <= p {
    written(m, &sum)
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
    } else if len(l) == 2 && aux(l) == 0 && aux(kid(l, 1)) == 0 && tag(lv) == LIST && !lasting(lv) {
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
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Levels. In normal form the parameters are in order, and the constant is at least each offset, so equal levels are one word.
/// `Type 0`.
/// A level in the making: its constant, and for each parameter 0 or one more than its offset.
/// A LEVEL with the LIST `lv` (or none) put for the parameters, in normal form.
/// Joins `l + k`.
/// Joins `l` with `lv` put in.
/// Of a UNIV node, the next.
/// Of two LEVELs in normal form.
/// Of two UNIV nodes, the greater.
/// Of two UNIV nodes.
/// The LIST `ls` of levels with the LIST `lv` (or none) put for the parameters, in normal form and in this heap.
/// The parameter of the pair at `i`.
/// The same, where that is one of `lv` as it stands, or a constant.
/// Two LISTs of levels.
fn add_constant(sum: &mut Sum, n: u64) {
fn add_instance(sum: &mut Sum, lv: T, l: T) {
fn add_level(sum: &mut Sum, l: T, k: u64) {
fn add_param(sum: &mut Sum, p: usize, k: u64) {
fn each_equal(a: T, b: T) -> bool {
fn instances(m: &mut M, lv: T, ls: T) -> T {
fn normals(m: &mut M, lv: T, ls: T) -> T {
fn one_instance(m: &mut M, lv: T, l: T) -> T {
fn param(l: T, i: usize) -> usize {
fn universe_of(m: &mut M, sum: &Sum) -> T {
fn written(m: &mut M, sum: &Sum) -> T {
pub fn at_most(a: T, b: T) -> bool {
pub fn equal(a: T, b: T) -> bool {
pub fn fits(u: T, v: T) -> bool {
pub fn max(m: &mut M, u: T, v: T) -> T {
pub fn normal(m: &mut M, lv: T, l: T) -> T {
pub fn put_in(m: &mut M, lv: T, ls: T) -> T {
pub fn succ(m: &mut M, u: T) -> T {
pub fn zero(m: &mut M) -> T {
pub struct Sum {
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
}
}
}
}
}
}
}
