// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Natural numbers of any size.
use std::cmp::Ordering;

/// S below 2^64; else L, with the lowest digit first and a highest digit that is not 0.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Big { S(u64), L(Vec<u64>) }
use Big::*;
impl Default for Big { fn default() -> Big { S(0) } }

/// 10^19, the highest power of ten in one digit.
const TEN: u64 = 10_000_000_000_000_000_000;

fn trim(mut a: &[u64]) -> &[u64] { while let [r @ .., 0] = a { a = r } a }
/// a += b; the carry out of a is returned. a is at least as long as b.
fn add_to(a: &mut [u64], b: &[u64]) -> bool {
    let (low, high) = a.split_at_mut(b.len());
    let mut c = false;
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_add(y); let (s, q) = s.overflowing_add(c as u64); *x = s; c = p | q }
    for x in high { if !c { break } (*x, c) = x.overflowing_add(1) }
    c
}
/// a -= b, for a >= b.
fn sub_from(a: &mut [u64], b: &[u64]) {
    let (low, high) = a.split_at_mut(b.len());
    let mut c = false;
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_sub(y); let (s, q) = s.overflowing_sub(c as u64); *x = s; c = p | q }
    for x in high { if !c { break } (*x, c) = x.overflowing_sub(1) }
}
fn sum(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut r = Vec::with_capacity(a.len() + 1);
    r.extend_from_slice(a);
    if add_to(&mut r, b) { r.push(1) }
    r
}
/// a.len() + b.len() digits; by Karatsuba's method where both are long.
fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut r = vec![0; a.len() + b.len()];
    if b.len() < 40 {
        for (i, &y) in b.iter().enumerate() {
            let mut c = 0;
            for (z, &x) in r[i..].iter_mut().zip(a) { let t = x as u128 * y as u128 + *z as u128 + c as u128; *z = t as u64; c = (t >> 64) as u64 }
            r[i + a.len()] = c;
        }
    } else if a.len() >= 2 * b.len() {
        for (i, part) in a.chunks(b.len()).enumerate() { add_to(&mut r[i * b.len()..], &product(part, b)); }
    } else {
        let h = a.len() / 2;
        let ((a0, a1), (b0, b1)) = (a.split_at(h), b.split_at(h));
        let (low, high, mut mid) = (product(a0, b0), product(a1, b1), product(&sum(a0, a1), &sum(b0, b1)));
        sub_from(&mut mid, trim(&low));
        sub_from(&mut mid, trim(&high));
        r[..2 * h].copy_from_slice(&low);
        r[2 * h..].copy_from_slice(&high);
        add_to(&mut r[h..], trim(&mid));
    }
    r
}
/// a /= d; the remainder is returned.
fn short_div(a: &mut [u64], d: u64) -> u64 {
    let mut r = 0;
    for x in a.iter_mut().rev() {
        let t = (r as u128) << 64 | *x as u128;
        *x = (t / d as u128) as u64;
        r = (t as u64).wrapping_sub(x.wrapping_mul(d));
    }
    r
}
/// a * 2^n, with one digit to spare at the top.
fn shifted(a: &[u64], n: usize) -> Vec<u64> {
    let (mut r, s, mut c) = (Vec::with_capacity(n / 64 + a.len() + 1), n % 64, 0);
    r.resize(n / 64, 0);
    for &x in a { r.push(x << s | c); c = x >> 1 >> (63 - s) }
    r.push(c);
    r
}
/// Long division (Knuth's algorithm D), for a >= b and b of two digits or more.
fn long_div(a: &[u64], b: &[u64]) -> (Big, Big) {
    let (n, s) = (b.len(), b[b.len() - 1].leading_zeros());
    let (mut u, v) = (shifted(a, s as usize), shifted(b, s as usize));
    let (v, v1, v2) = (&v[..n], v[n - 1] as u128, v[n - 2] as u128);
    let mut q = vec![0; a.len() - n + 1];
    for j in (0..q.len()).rev() {
        let w = &mut u[j..=j + n];
        let top = (w[n] as u128) << 64 | w[n - 1] as u128;
        let mut g = (top / v1).min(u64::MAX as u128);
        let mut rest = top - g * v1;
        while rest >> 64 == 0 && g * v2 > (rest << 64 | w[n - 2] as u128) { g -= 1; rest += v1 }
        let mut c = 0;
        for (x, &y) in w.iter_mut().zip(v) {
            let t = g * y as u128 + c as u128;
            let (d, under) = x.overflowing_sub(t as u64);
            *x = d;
            c = (t >> 64) as u64 + under as u64;
        }
        // The guess is right or one too high.
        if w[n] < c { g -= 1; add_to(&mut w[..n], v); }
        w[n] = 0;
        q[j] = g as u64;
    }
    (Big::make(q), Big::make(u).shr(s))
}

impl Big {
    fn make(mut v: Vec<u64>) -> Big {
        v.truncate(trim(&v).len());
