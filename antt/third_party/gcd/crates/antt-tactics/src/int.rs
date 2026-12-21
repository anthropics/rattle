// Copyright 2013-2014 The Rust Project Developers. See the COPYRIGHT
// file at the top-level directory of this distribution and at
// http://rust-lang.org/COPYRIGHT.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-15

//! A signed whole number of any size.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(Repr);

/// A number is `Big` (sign, then limbs from the lowest, the last not 0) just if it does not fit `i128`, so equal numbers are equal data.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    Small(i128),
    Big(bool, Vec<u64>),
}
use Repr::{Big, Small};

fn mag_cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn mag_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u128;
    for (i, x) in a.iter().enumerate() {
        carry += u128::from(*x) + u128::from(b.get(i).copied().unwrap_or(0));
        out.push(carry as u64);
        carry >>= 64;
    }
    out.push(carry as u64);
    out
}

/// `a - b`, for `a ≥ b`.
fn mag_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, x) in a.iter().enumerate() {
        let (d, b1) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        out.push(d);
        borrow = b1 || b2;
    }
    out
}

fn mag_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, y) in b.iter().enumerate() {
            carry += u128::from(*x) * u128::from(*y) + u128::from(out[i + j]);
            out[i + j] = carry as u64;
            carry >>= 64;
        }
        out[i + b.len()] = carry as u64;
    }
    out
}

/// Quotient and remainder (Knuth's algorithm D). `b` is not 0 and has no leading 0.
fn mag_divrem(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if mag_cmp(a, b) == Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (d, mut rem) = (u128::from(b[0]), 0u128);
        let mut q = vec![0u64; a.len()];
        for i in (0..a.len()).rev() {
            let cur = (rem << 64) | u128::from(a[i]);
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        return (q, vec![rem as u64]);
    }
    let s = b[b.len() - 1].leading_zeros();
    let shl = |v: &[u64]| -> Vec<u64> {
        let mut out = Vec::with_capacity(v.len() + 1);
        let mut carry = 0u64;
        for x in v {
            out.push((x << s) | carry);
            carry = if s == 0 { 0 } else { x >> (64 - s) };
        }
        out.push(carry);
        out
    };
    let (mut u, mut v) = (shl(a), shl(b));
    v.pop();
    let (n, m) = (v.len(), a.len() - b.len());
    let mut q = vec![0u64; m + 1];
    let (top, second) = (u128::from(v[n - 1]), u128::from(v[n - 2]));
    for j in (0..=m).rev() {
        let head = (u128::from(u[j + n]) << 64) | u128::from(u[j + n - 1]);
        let (mut qh, mut rh) = (head / top, head % top);
        while qh >> 64 != 0 || qh * second > ((rh << 64) | u128::from(u[j + n - 2])) {
            qh -= 1;
            rh += top;
            if rh >> 64 != 0 {
                break;
            }
        }
        let (mut carry, mut borrow) = (0u128, false);
        for i in 0..n {
            carry += qh * u128::from(v[i]);
            let (d, b1) = u[i + j].overflowing_sub(carry as u64);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            u[i + j] = d;
            borrow = b1 || b2;
            carry >>= 64;
        }
        let (d, b1) = u[j + n].overflowing_sub(carry as u64);
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        u[j + n] = d;
        if b1 || b2 {
            qh -= 1;
            let mut carry = 0u128;
            for i in 0..n {
                carry += u128::from(u[i + j]) + u128::from(v[i]);
                u[i + j] = carry as u64;
                carry >>= 64;
            }
            u[j + n] = u[j + n].wrapping_add(carry as u64);
        }
        q[j] = qh as u64;
    }
    let rem = (0..n)
        .map(|i| {
            if s == 0 {
                u[i]
            } else {
                (u[i] >> s) | (u[i + 1] << (64 - s))
            }
        })
        .collect();
    (q, rem)
}

pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shift = (a | b).trailing_zeros();
    (a, b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    while (a | b) >> 64 != 0 {
        (a, b) = (a.min(b), a.max(b));
        b = if b >> 16 > a { b % a } else { b - a };
        if b == 0 {
            return a << shift;
        }
        b >>= b.trailing_zeros();
    }
    let (mut a, mut b) = (a as u64, b as u64);
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 || a == 1 {
            return u128::from(a) << shift;
        }
    }
}

impl Int {
    pub const ZERO: Int = Int(Small(0));
    pub const ONE: Int = Int(Small(1));

    fn from_mag(neg: bool, mut m: Vec<u64>) -> Int {
        while m.last() == Some(&0) {
            m.pop();
        }
        if m.len() <= 2 {
            let v = u128::from(m.first().copied().unwrap_or(0))
                | (u128::from(m.get(1).copied().unwrap_or(0)) << 64);
            if v <= i128::MAX as u128 {
                return Int(Small(if neg { -(v as i128) } else { v as i128 }));
            }
            if neg && v == 1 << 127 {
                return Int(Small(i128::MIN));
            }
        }
        Int(Big(neg, m))
    }

    fn from_u128(v: u128) -> Int {
        i128::try_from(v).map_or_else(
            |_| Int(Big(false, vec![v as u64, (v >> 64) as u64])),
            |v| Int(Small(v)),
        )
    }

    /// Sign and limbs; `buf` holds the limbs of a small number.
    fn parts<'a>(&'a self, buf: &'a mut [u64; 2]) -> (bool, &'a [u64]) {
        match &self.0 {
            Small(v) => {
                let m = v.unsigned_abs();
                *buf = [m as u64, (m >> 64) as u64];
                let len = if buf[1] != 0 {
                    2
                } else {
                    usize::from(buf[0] != 0)
                };
                (*v < 0, &buf[..len])
            }
            Big(neg, m) => (*neg, m),
        }
    }

    /// From a sign and the bytes of the magnitude, the lowest first.
    pub fn from_le_bytes(neg: bool, bytes: &[u8]) -> Int {
        let limb = |c: &[u8]| c.iter().rev().fold(0u64, |s, b| (s << 8) | u64::from(*b));
        Int::from_mag(neg, bytes.chunks(8).map(limb).collect())
    }

    /// The bytes of the magnitude, the lowest first, the last not 0.
    pub fn to_le_bytes(&self) -> Vec<u8> {
        let mut buf = [0; 2];
        let limbs = self.parts(&mut buf).1;
        let mut out: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    pub fn to_i128(&self) -> Option<i128> {
        match self.0 {
            Small(v) => Some(v),
            Big(..) => None,
        }
    }

    pub fn pow2(k: u32) -> Int {
        if k < 127 {
            return Int(Small(1 << k));
        }
        let mut m = vec![0u64; k as usize / 64 + 1];
        m[k as usize / 64] = 1 << (k % 64);
        Int::from_mag(false, m)
    }

    /// The number of bits of the magnitude.
    pub fn bits(&self) -> u32 {
        match &self.0 {
            Small(v) => 128 - v.unsigned_abs().leading_zeros(),
            Big(_, m) => 64 * m.len() as u32 - m[m.len() - 1].leading_zeros(),
        }
    }

    /// Its length for the budget: the limbs, and 1 if it is small.
    #[inline]
    pub(super) fn words(&self) -> usize {
        match &self.0 {
            Small(_) => 1,
            Big(_, m) => m.len(),
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self.0, Small(0))
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        matches!(self.0, Small(1))
    }

    #[inline]
    pub fn is_neg(&self) -> bool {
        match self.0 {
            Small(v) => v < 0,
            Big(neg, _) => neg,
        }
    }

    #[inline]
    pub fn is_pos(&self) -> bool {
        match self.0 {
            Small(v) => v > 0,
            Big(neg, _) => !neg,
        }
    }

    pub fn signum(&self) -> i32 {
        i32::from(self.is_pos()) - i32::from(self.is_neg())
    }

    pub fn abs(&self) -> Int {
        if self.is_neg() { -self } else { self.clone() }
    }

    #[cold]
    fn add_slow(&self, o: &Int, flip: bool) -> Int {
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let ((s, a), (t, b)) = (self.parts(&mut b1), o.parts(&mut b2));
        let t = t != flip;
        if s == t {
            Int::from_mag(s, mag_add(a, b))
        } else if mag_cmp(a, b) == Ordering::Less {
            Int::from_mag(t, mag_sub(b, a))
        } else {
            Int::from_mag(s, mag_sub(a, b))
        }
    }

