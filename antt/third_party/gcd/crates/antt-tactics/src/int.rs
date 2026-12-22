


















































                        m.pop();
                    "{}{}",
                    2
                    break;
                    f,
                    groups.pop().unwrap_or(0)
                    groups.push(r.first().copied().unwrap_or(0));
                    if *neg { "-" } else { "" },
                    let (q, r) = mag_divrem(&m, &[10_000_000_000_000_000_000]);
                    m = q;
                    mag_cmp(a, b)
                    mag_cmp(b, a)
                    Ordering::Greater
                    Ordering::Greater
                    Ordering::Less
                    Ordering::Less
                    usize::from(buf[0] != 0)
                    while m.last() == Some(&0) {
                    }
                && b != -1
                &(&a * &Int::from(i128::from(p))) + &(&b * &Int::from(i128::from(q)))
                (*v < 0, &buf[..len])
                (b.clone(), a.div_trunc(&b).1)
                (m[i] >> s) | (m.get(i + 1).copied().unwrap_or(0) << (64 - s))
                (mix(m[0], m[1]), mix(m[2], m[3]))
                (u[i] >> s) | (u[i + 1] << (64 - s))
                (x, y) = (y, x - q * y);
                )?;
                *buf = [m as u64, (m >> 64) as u64];
                .collect();
                .enumerate()
                .iter()
                .map(|(i, l)| if i < at { *l } else { l & low })
                .take(at + 1)
                break;
                carry += u128::from(u[i + j]) + u128::from(v[i]);
                carry >>= 64;
                groups.iter().rev().try_for_each(|g| write!(f, "{g:019}"))
                if *s {
                if *s {
                if *t {
                if q != (x + m[1]) / (y + m[3]) {
                let (mut m, mut groups) = (m.to_vec(), Vec::new());
                let len = if buf[1] != 0 {
                let m = v.unsigned_abs();
                let q = (x + m[0]) / (y + m[2]);
                let q = a / b;
                m = [m[2], m[3], m[0] - q * m[2], m[1] - q * m[3]];
                m[i]
                return (Int(Small((a / b).into())), Int(Small((a % b).into())));
                return (Int(Small(q)), Int(Small(a - q * b)));
                return Int(Small(i128::MIN));
                return Int(Small(if neg { -(v as i128) } else { v as i128 }));
                u[i + j] = carry as u64;
                u[i]
                while !m.is_empty() {
                write!(
                | (u128::from(m.get(1).copied().unwrap_or(0)) << 64);
                }
                }
                }
                }
                }
                } else {
                } else {
                } else {
                } else {
                };
            && *a as i64 as i128 == *a
            && *b as i64 as i128 == *b
            && let Some(p) = a.checked_mul(*b)
            && let Some(s) = a.checked_add(*b)
            && let Some(s) = a.checked_sub(*b)
            &g * &Int::pow2(s.min(t))
            &q - &Int::ONE
            (_, Big(t, _)) => {
            (a, b) = if m[1] == 0 {
            (Big(s, _), _) => {
            (Big(s, a), Big(t, b)) if s == t => {
            (Small(a), Small(b)) => a.cmp(b),
            (Small(a), Small(b)) => Int::from_u128(gcd_u128(a.unsigned_abs(), b.unsigned_abs())),
            // (`b` is 0)
            _ => a,
            Big(..) => None,
            Big(_, m) => 64 * m.len() as u32 - m[m.len() - 1].leading_zeros(),
            Big(_, m) => m.len(),
            Big(neg, _) => !neg,
            Big(neg, _) => neg,
            Big(neg, m) => (*neg, m),
            Big(neg, m) => Int::from_mag(!neg, m),
            Big(neg, m) => {
            borrow = b1 || b2;
            carry += qh * u128::from(v[i]);
            carry += u128::from(*x) * u128::from(*y) + u128::from(out[i + j]);
            carry = if s == 0 { 0 } else { x >> (64 - s) };
            carry >>= 64;
            carry >>= 64;
            for i in 0..n {
            g
            if *b != -1 {
            if let (Ok(a), Ok(b)) = (i64::try_from(*a), i64::try_from(*b))
            if neg && v == 1 << 127 {
            if rh >> 64 != 0 {
            if s == 0 {
            if s == 0 {
            if v <= i128::MAX as u128 {
            Int::from_mag(s, mag_add(a, b))
            Int::from_mag(s, mag_sub(a, b))
            Int::from_mag(t, mag_sub(b, a))
            k % 64,
            let (at, low) = (k as usize / 64, (1u64 << (k % 64)) - 1);
            let (d, b1) = u[i + j].overflowing_sub(carry as u64);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            let (mut x, mut y, mut m) = (top(&a), top(&b), [1i64, 0, 0, 1]);
            let cur = (rem << 64) | u128::from(a[i]);
            let drop = a.bits() - 62;
            let mix = |p: i64, q: i64| {
            let mut carry = 0u128;
            let q = self.shr(k);
            let r = a
            let top = |n: &Int| n.shr(drop).to_i128().expect("62 bits") as i64;
            let v = u128::from(m.first().copied().unwrap_or(0))
            m.pop();
            out.pop();
            out.push((x << s) | carry);
            out[i + j] = carry as u64;
            q
            q[i] = (cur / d) as u64;
            qh -= 1;
            qh -= 1;
            rem = cur % d;
            return (-self, Int::ZERO);
            return (if s != t { -q } else { q }, Int::from_mag(s, r));
            return (self + o).abs();
            return a << shift;
            return Int(Small((*a as i64 as i128) * (*b as i64 as i128)));
            return Int(Small(1 << k));
            return Int(Small(p));
            return Int(Small(s));
            return Int(Small(s));
            return Int::from_u128(gcd_u128(a.unsigned_abs(), b.unsigned_abs()));
            return Int::from_u128(v.unsigned_abs().checked_shr(k).unwrap_or(0));
            return Int::pow2(s.min(t));
            return Int::ZERO;
            return self.clone();
            return u128::from(a) << shift;
            rh += top;
            self.clone()
            self.div_trunc(d).0
            self.parts(&mut buf).1.get(k as usize / 64..).unwrap_or(&[]),
            Small(_) => -&self,
            Small(_) => 1,
            Small(v) => 128 - v.unsigned_abs().leading_zeros(),
            Small(v) => Some(v),
            Small(v) => v < 0,
            Small(v) => v > 0,
            Small(v) => write!(f, "{v}"),
            Small(v) => {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut a, &mut b);
            u[i + j] = d;
            u[j + n] = u[j + n].wrapping_add(carry as u64);
            while y + m[2] != 0 && y + m[3] != 0 {
            {
            |_| Int(Big(false, vec![v as u64, (v >> 64) as u64])),
            |v| Int(Small(v)),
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
            };
            };
        &Int::ZERO - self
        &self * &o
        &self + &o
        &self - &o
        (&(self + self) + d).div_floor(&(d + d))
        (a, b) = (a.min(b), a.max(b));
        (Int::from_mag(s != t, q), Int::from_mag(s, r))
        )
        );
        -&(-self).div_floor(d)
        .cmp(&b.len())
        .collect();
        .map(|i| {
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
        // (the powers of 2 apart, then Lehmer's algorithm: Euclid's steps on the leading bits, applied together)
        64 * at as u32 + m[at].trailing_zeros()
        assert!(!d.is_zero(), "division by 0");
        b -= a;
        b = if b >> 16 > a { b % a } else { b - a };
        b >>= b.trailing_zeros();
        b >>= b.trailing_zeros();
        borrow = b1 || b2;
        carry += u128::from(*x) + u128::from(b.get(i).copied().unwrap_or(0));
        carry >>= 64;
        fmt::Display::fmt(self, f)
        for (j, y) in b.iter().enumerate() {
        for i in (0..a.len()).rev() {
        for i in 0..n {
        for x in v {
        i128::try_from(v).map_or_else(
        i32::from(self.is_pos()) - i32::from(self.is_neg())
        if !r.is_zero() && r.is_neg() != d.is_neg() {
        if a < b {
        if a > b {
        if b == 0 {
        if b == 0 || a == 1 {
        if b1 || b2 {
        if d.is_one() {
        if d.is_one() {
        if d.is_one() {
        if k + 1 == d.bits() {
        if k < 127 {
        if let (Small(a), Small(b)) = (&self.0, &d.0) {
        if let (Small(a), Small(b)) = (&self.0, &o.0)
        if let (Small(a), Small(b)) = (&self.0, &o.0)
        if let (Small(a), Small(b)) = (&self.0, &o.0)
        if let (Small(a), Small(b)) = (&self.0, &o.0)
        if let (Small(a), Small(b)) = (&self.0, &o.0) {
        if let Small(v) = self.0 {
        if m.len() <= 2 {
        if r.is_neg() { &r + &d.abs() } else { r }
        if s + 1 == self.bits() || t + 1 == o.bits() {
        if s == t {
        if s.min(t) == 0 {
        if self.is_neg() { -self } else { self.clone() }
        if self.is_zero() || o.is_zero() {
        Int(Big(neg, m))
        Int(Small(v))
        Int::from_mag(false, (0..m.len()).map(limb).collect())
        Int::from_mag(false, m)
        Int::from_mag(neg, bytes.chunks(8).map(limb).collect())
        Int::from_mag(s != t, mag_mul(a, b))
        let ((s, a), (t, b)) = (self.parts(&mut b1), d.parts(&mut b2));
        let ((s, a), (t, b)) = (self.parts(&mut b1), o.parts(&mut b2));
        let ((s, a), (t, b)) = (self.parts(&mut b1), o.parts(&mut b2));
        let (d, b1) = u[j + n].overflowing_sub(carry as u64);
        let (d, b1) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        let (d, mut rem) = (u128::from(b[0]), 0u128);
        let (m, s) = (
        let (mut a, mut b) = (self.shr(s), o.shr(t));
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let (mut carry, mut borrow) = (0u128, false);
        let (mut qh, mut rh) = (head / top, head % top);
        let (q, r) = mag_divrem(a, b);
        let (q, r) = self.div_trunc(d);
        let (s, t) = (self.twos(), o.twos());
        let at = m.iter().position(|l| *l != 0).expect("not 0");
        let g = match (&a.0, &b.0) {
        let head = (u128::from(u[j + n]) << 64) | u128::from(u[j + n - 1]);
        let k = d.twos();
        let limb = |c: &[u8]| c.iter().rev().fold(0u64, |s, b| (s << 8) | u64::from(*b));
        let limb = |i: usize| {
        let limbs = self.parts(&mut buf).1;
        let m = self.parts(&mut buf).1;
        let mut buf = [0; 2];
        let mut buf = [0; 2];
        let mut buf = [0; 2];
        let mut carry = 0u128;
        let mut carry = 0u64;
        let mut m = vec![0u64; k as usize / 64 + 1];
        let mut out = Vec::with_capacity(v.len() + 1);
        let mut out: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
        let mut q = vec![0u64; a.len()];
        let r = self.div_trunc(d).1;
        let t = t != flip;
        m[k as usize / 64] = 1 << (k % 64);
        match &self.0 {
        match &self.0 {
        match &self.0 {
        match &self.0 {
        match (&self.0, &o.0) {
        match self.0 {
        match self.0 {
        match self.0 {
        match self.0 {
        matches!(self.0, Small(0))
        matches!(self.0, Small(1))
        out
        out
        out.push(carry as u64);
        out.push(carry);
        out.push(d);
        out[i + b.len()] = carry as u64;
        q[j] = qh as u64;
        return (q, vec![rem as u64]);
        return (Vec::new(), a.to_vec());
        return a | b;
        self.add_slow(o, false)
        self.add_slow(o, true)
        self.mul_slow(o)
        Some(self.cmp(o))
        u[j + n] = d;
        while m.last() == Some(&0) {
        while matches!(a.0, Big(..)) && !b.is_zero() {
        while out.last() == Some(&0) {
        while qh >> 64 != 0 || qh * second > ((rh << 64) | u128::from(u[j + n - 2])) {
        {
        {
        {
        {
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
        } else if mag_cmp(a, b) == Ordering::Less {
        } else {
        } else {
        } else {
        } else {
        })
        };
        };
    #[cold]
    #[cold]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    (a, b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    (q, rem)
    /// `self / d`, where `d` divides `self`.
    /// A whole number nearest to `self / d`, for `d > 0`.
    /// From a sign and the bytes of the magnitude, the lowest first.
    /// How many times 2 divides a number that is not 0.
    /// Its length for the budget: the limbs, and 1 if it is small.
    /// Sign and limbs; `buf` holds the limbs of a small number.
    /// The bytes of the magnitude, the lowest first, the last not 0.
    /// The greatest common divisor, at least 0.
    /// The greatest whole number that is at most `self / d`.
    /// The least whole number that is at least `self / d`.
    /// The magnitude without its lowest `k` bits.
    /// The number of bits of the magnitude.
    /// The quotient rounded toward 0, and its remainder. Panics if `d` is 0.
    /// The remainder in `0 .. |d|`.
    a.len()
    Big(bool, Vec<u64>),
    fn add(self, o: &Int) -> Int {
    fn add(self, o: Int) -> Int {
    fn add_slow(&self, o: &Int, flip: bool) -> Int {
    fn cmp(&self, o: &Int) -> Ordering {
    fn div_trunc(&self, d: &Int) -> (Int, Int) {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn from(v: i128) -> Int {
    fn from_mag(neg: bool, mut m: Vec<u64>) -> Int {
    fn from_u128(v: u128) -> Int {
    fn mul(self, o: &Int) -> Int {
    fn mul(self, o: Int) -> Int {
    fn mul_slow(&self, o: &Int) -> Int {
    fn neg(self) -> Int {
    fn neg(self) -> Int {
    fn partial_cmp(&self, o: &Int) -> Option<Ordering> {
    fn parts<'a>(&'a self, buf: &'a mut [u64; 2]) -> (bool, &'a [u64]) {
    fn sub(self, o: &Int) -> Int {
    fn sub(self, o: Int) -> Int {
    fn twos(&self) -> u32 {
    for (i, x) in a.iter().enumerate() {
    for (i, x) in a.iter().enumerate() {
    for (i, x) in a.iter().enumerate() {
    for j in (0..=m).rev() {
    if a == 0 || b == 0 {
    if b.len() == 1 {
    if mag_cmp(a, b) == Ordering::Less {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (mut a, mut b) = (a as u64, b as u64);
    let (mut u, mut v) = (shl(a), shl(b));
    let (n, m) = (v.len(), a.len() - b.len());
    let (top, second) = (u128::from(v[n - 1]), u128::from(v[n - 2]));
    let mut borrow = false;
    let mut carry = 0u128;
    let mut out = vec![0u64; a.len() + b.len()];
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut out = Vec::with_capacity(a.len());
    let mut q = vec![0u64; m + 1];
    let rem = (0..n)
    let s = b[b.len() - 1].leading_zeros();
    let shift = (a | b).trailing_zeros();
    let shl = |v: &[u64]| -> Vec<u64> {
    loop {
    out
    out
    out
    out.push(carry as u64);
    pub const ONE: Int = Int(Small(1));
    pub const ZERO: Int = Int(Small(0));
    pub fn abs(&self) -> Int {
    pub fn bits(&self) -> u32 {
    pub fn div_ceil(&self, d: &Int) -> Int {
    pub fn div_exact(&self, d: &Int) -> Int {
    pub fn div_floor(&self, d: &Int) -> Int {
    pub fn div_round(&self, d: &Int) -> Int {
    pub fn from_le_bytes(neg: bool, bytes: &[u8]) -> Int {
    pub fn gcd(&self, o: &Int) -> Int {
    pub fn is_neg(&self) -> bool {
    pub fn is_one(&self) -> bool {
    pub fn is_pos(&self) -> bool {
    pub fn is_zero(&self) -> bool {
    pub fn pow2(k: u32) -> Int {
    pub fn rem_euclid(&self, d: &Int) -> Int {
    pub fn signum(&self) -> i32 {
    pub fn to_i128(&self) -> Option<i128> {
    pub fn to_le_bytes(&self) -> Vec<u8> {
    pub(super) fn shr(&self, k: u32) -> Int {
    pub(super) fn words(&self) -> usize {
    Small(i128),
    type Output = Int;
    type Output = Int;
    type Output = Int;
    type Output = Int;
    type Output = Int;
    type Output = Int;
    type Output = Int;
    type Output = Int;
    v.pop();
    while (a | b) >> 64 != 0 {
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
    }
    }
    }
    }
    }
    }
    };
#[cfg(test)]
#[derive(Clone, PartialEq, Eq, Hash)]
#[derive(Clone, PartialEq, Eq, Hash)]
//
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// Copyright 2013-2014 The Rust Project Developers. See the COPYRIGHT
// except according to those terms.
// file at the top-level directory of this distribution and at
// http://rust-lang.org/COPYRIGHT.
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// Modified by Anthropic, 2026-12-15
// option. This file may not be copied, modified, or distributed
//! A signed whole number of any size.
/// `a - b`, for `a ≥ b`.
/// A number is `Big` (sign, then limbs from the lowest, the last not 0) just if it does not fit `i128`, so equal numbers are equal data.
/// Quotient and remainder (Knuth's algorithm D). `b` is not 0 and has no leading 0.
enum Repr {
fn mag_add(a: &[u64], b: &[u64]) -> Vec<u64> {
fn mag_cmp(a: &[u64], b: &[u64]) -> Ordering {
fn mag_divrem(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
fn mag_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
fn mag_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
impl Add for &Int {
impl Add for Int {
impl fmt::Debug for Int {
impl fmt::Display for Int {
impl From<i128> for Int {
impl Int {
impl Mul for &Int {
impl Mul for Int {
impl Neg for &Int {
impl Neg for Int {
impl Ord for Int {
impl PartialOrd for Int {
impl Sub for &Int {
impl Sub for Int {
mod tests;
pub struct Int(Repr);
pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
use Repr::{Big, Small};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};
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
