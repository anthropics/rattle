













                0
                0
                x
                x
                x
                x % y
                x - y
                x / y
                y
                y
            1u64 << y
            assert!(x == 2 && y < 64);
            assert!(y < 64);
            aux(kid(list, i + 1)),
            aux(kid(list, i + 2)),
            aux(kid(list, i + 3)),
            aux(kid(list, i)),
            if x < y {
            if x < y {
            if x < y {
            if y == 0 {
            if y == 0 {
            limb_at(limbs, i + 1),
            limb_at(limbs, i + 2),
            limb_at(limbs, i),
            x * (1u64 << y)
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
        );
        );
        0
        1
        2
        _ => panic!(),
        i += 1;
        i += 1;
        i += 3;
        i += 4;
        kids.push(mk0(m, NAT, numbers[i]));
        let (a, b, c, d) = (
        let (x, y, z) = (
        let list = list_of(m, &to_digits(&n));
        long(m, op, x, y)
        mk0(m, NAT, 0)
        mk0(m, NAT, n[0])
        mk0(m, NAT, short(op, aux(x), aux(y)))
        mk1(m, BIG, 0, list)
        OP_ADD => x + y,
        OP_AND => x & y,
        OP_COMPARE => order(x, y),
        OP_DIV => {
        OP_MAX => {
        OP_MIN => {
        OP_MOD => {
        OP_MUL => x * y,
        OP_OR => x | y,
        OP_POW => {
        OP_SHL => {
        OP_SHR => x >> y,
        OP_SUB => {
        OP_XOR => x ^ y,
        out.push(a + b % 0x1_0000 * 0x1_0000_0000_0000);
        out.push(aux(kid(list, i)));
        out.push(b / 0x1_0000 + c % 0x1_0000_0000 * 0x1_0000_0000);
        out.push(c / 0x1_0000_0000 + d * 0x1_0000);
        out.push(x % 0x1_0000_0000_0000);
        out.push(x / 0x1_0000_0000_0000 + y % 0x1_0000_0000 * 0x1_0000);
        out.push(y / 0x1_0000_0000 + z % 0x1_0000 * 0x1_0000_0000);
        out.push(z / 0x1_0000);
        return from_digits(kid(v, 0));
        }
        }
        }
        }
        }
        }
        }
    arith(m, op, x, y)
    assert!(tag(o) == NAT);
    aux(o) == 0
    finish(m, LIST, 0, kids)
    if i < limbs.len() { limbs[i] } else { 0 }
    if n.len() == 0 {
    if tag(v) != NAT {
    if tag(x) == NAT && tag(y) == NAT && advice::native::is_short(op, aux(x), aux(y)) {
    if x < y {
    let (mut out, mut i) = (Vec::with_capacity(2 * limbs.len()), 0);
    let (mut out, mut i) = (Vec::with_capacity(len(list)), 0);
    let mut i = 0;
    let mut kids = buffer(m);
    let mut out = Vec::new();
    let n = wide::arith(op, &limbs(x), &limbs(y));
    let o = with_word(m, OP_COMPARE, x, y);
    let y = mk0(m, NAT, y);
    match op {
    out
    out
    out
    out.push(aux(v));
    tag(v) == NAT || tag(v) == BIG
    while i < len(list) {
    while i < len(list) {
    while i < limbs.len() {
    while i < numbers.len() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if n.len() == 1 {
    } else if x == y {
    } else {
    } else {
    } else {
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Arithmetic on the literals NAT and BIG.
/// 0, 1 or 2 for less, equal or greater.
/// An operation on two numerals.
/// Appends the numbers of a LIST, from place `i` on.
/// Four digits of 48 bits for three limbs of 64. A digit lies in its word, where a limb would take a node.
/// The answer, where advice has found that it is one word.
fn from_digits(list: T) -> Vec<u64> {
fn limb_at(limbs: &Vec<u64>, i: usize) -> u64 {
fn limbs(v: T) -> Vec<u64> {
fn long(m: &mut M, op: u8, x: T, y: T) -> T {
pub fn arith(m: &mut M, op: u8, x: T, y: T) -> T {
pub fn is_below(m: &mut M, x: T, y: u64) -> bool {
pub fn is_numeral(v: T) -> bool {
pub fn list_of(m: &mut M, numbers: &Vec<u64>) -> T {
pub fn order(x: u64, y: u64) -> u64 {
pub fn push_numbers(out: &mut Vec<u64>, list: T, mut i: usize) {
pub fn short(op: u8, x: u64, y: u64) -> u64 {
pub fn to_digits(limbs: &Vec<u64>) -> Vec<u64> {
pub fn with_word(m: &mut M, op: u8, x: T, y: u64) -> T {
use crate::prelude::*;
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
