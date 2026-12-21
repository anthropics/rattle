// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Levels. In normal form the parameters are in order, and the constant is at least each offset, so equal levels are one word.
use crate::prelude::*;
use store::{get, put};

/// A level in the making: its constant, and for each parameter 0 or one more than its offset.
pub struct Sum {
    constant: u64,
    offsets: Vec<u64>,
}

fn add_constant(sum: &mut Sum, n: u64) {
    if sum.constant < n {
        sum.constant = n;
    }
}

fn add_param(sum: &mut Sum, p: usize, k: u64) {
    while sum.offsets.len() <= p {
        sum.offsets.push(0);
    }
    let more = k + 1;
    if sum.offsets[p] < more {
        sum.offsets[p] = more;
    }
    add_constant(sum, k)
}

/// The parameter of the pair at `i`.
#[inline(always)]
fn param(l: T, i: usize) -> usize {
    assert!(tag(kid(l, i)) == PARAM);
    aux(kid(l, i)) as usize
}

/// Joins `l + k`.
fn add_level(sum: &mut Sum, l: T, k: u64) {
    add_constant(sum, aux(l) + k);
    let mut i = 0;
    while i < len(l) {
        add_param(sum, param(l, i), aux(kid(l, i + 1)) + k);
        i += 2;
    }
}

/// Joins `l` with `lv` put in.
fn add_instance(sum: &mut Sum, lv: T, l: T) {
    add_constant(sum, aux(l));
    let mut i = 0;
    while i < len(l) {
        add_level(sum, kid(lv, param(l, i)), aux(kid(l, i + 1)));
        i += 2;
    }
}

fn written(m: &mut M, sum: &Sum) -> T {
    advice::tick(&mut m.adv, sum.offsets.len() as u64);
    let mut kids = buffer(m);
    let mut p = 0;
    while p < sum.offsets.len() {
        if sum.offsets[p] != 0 {
            kids.push(mk0(m, PARAM, p as u64));
            kids.push(mk0(m, NAT, sum.offsets[p] - 1));
        }
        p += 1;
    }
    finish(m, LEVEL, sum.constant, kids)
}

/// A LEVEL with the LIST `lv` (or none) put for the parameters, in normal form.
pub fn normal(m: &mut M, lv: T, l: T) -> T {
    let mut sum = Sum {
        constant: 0,
        offsets: Vec::new(),
    };
    if is_none(lv) {
        add_level(&mut sum, l, 0)
    } else {
        add_instance(&mut sum, lv, l)
    }
    written(m, &sum)
}

/// The same, where that is one of `lv` as it stands, or a constant.
#[inline(always)]
fn one_instance(m: &mut M, lv: T, l: T) -> T {
    if len(l) == 0 {
        mk0(m, LEVEL, aux(l))
    } else if len(l) == 2 && aux(l) == 0 && aux(kid(l, 1)) == 0 && tag(lv) == LIST && !lasting(lv) {
        kid(lv, param(l, 0))
    } else {
        normal(m, lv, l)
    }
}

fn normals(m: &mut M, lv: T, ls: T) -> T {
    let mut kids = buffer(m);
    let mut i = 0;
    while i < len(ls) {
        kids.push(one_instance(m, lv, kid(ls, i)));
