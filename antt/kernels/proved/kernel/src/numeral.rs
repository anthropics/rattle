// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic on the literals NAT and BIG.
use crate::prelude::*;

#[inline(always)]
pub fn is_numeral(v: T) -> bool {
    tag(v) == NAT || tag(v) == BIG
}

/// Appends the numbers of a LIST, from place `i` on.
pub fn push_numbers(out: &mut Vec<u64>, list: T, mut i: usize) {
    while i < len(list) {
        out.push(aux(kid(list, i)));
        i += 1;
    }
}

pub fn list_of(m: &mut M, numbers: &Vec<u64>) -> T {
    let mut kids = buffer(m);
    let mut i = 0;
    while i < numbers.len() {
        kids.push(mk0(m, NAT, numbers[i]));
        i += 1;
    }
    finish(m, LIST, 0, kids)
}

#[inline(always)]
fn limb_at(limbs: &Vec<u64>, i: usize) -> u64 {
    if i < limbs.len() { limbs[i] } else { 0 }
}

/// Four digits of 48 bits for three limbs of 64. A digit lies in its word, where a limb would take a node.
pub fn to_digits(limbs: &Vec<u64>) -> Vec<u64> {
    let (mut out, mut i) = (Vec::with_capacity(2 * limbs.len()), 0);
    while i < limbs.len() {
        let (x, y, z) = (
            limb_at(limbs, i),
            limb_at(limbs, i + 1),
            limb_at(limbs, i + 2),
        );
        out.push(x % 0x1_0000_0000_0000);
        out.push(x / 0x1_0000_0000_0000 + y % 0x1_0000_0000 * 0x1_0000);
        out.push(y / 0x1_0000_0000 + z % 0x1_0000 * 0x1_0000_0000);
        out.push(z / 0x1_0000);
        i += 3;
    }
    out
}

fn from_digits(list: T) -> Vec<u64> {
    let (mut out, mut i) = (Vec::with_capacity(len(list)), 0);
    while i < len(list) {
        let (a, b, c, d) = (
            aux(kid(list, i)),
            aux(kid(list, i + 1)),
            aux(kid(list, i + 2)),
            aux(kid(list, i + 3)),
        );
        out.push(a + b % 0x1_0000 * 0x1_0000_0000_0000);
        out.push(b / 0x1_0000 + c % 0x1_0000_0000 * 0x1_0000_0000);
        out.push(c / 0x1_0000_0000 + d * 0x1_0000);
        i += 4;
    }
    out
}

fn limbs(v: T) -> Vec<u64> {
    if tag(v) != NAT {
        return from_digits(kid(v, 0));
    }
    let mut out = Vec::new();
    out.push(aux(v));
    out
}

#[inline(never)]
fn long(m: &mut M, op: u8, x: T, y: T) -> T {
    let n = wide::arith(op, &limbs(x), &limbs(y));
    if n.len() == 0 {
        mk0(m, NAT, 0)
    } else if n.len() == 1 {
        mk0(m, NAT, n[0])
    } else {
        let list = list_of(m, &to_digits(&n));
        mk1(m, BIG, 0, list)
    }
}

