




                let x = x.small64().unwrap();
                return s.push_str(&if pad { format!("{x:019}") } else { x.to_string() });
            (_, Small(0)) => (Small(0), self.clone()),
            (Large(_), Small(_)) => false,
            (Large(a), Large(b)) => a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())) != Ordering::Greater,
            (Large(a), Small(b)) => { let mut q = a.clone(); let r = short_div(&mut q, *b); (Big::make(q), Small(r)) }
            (Small(_), Large(_)) => true,
            (Small(a), Small(b)) => (Small(a / b), Small(a % b)),
            (Small(a), Small(b)) => a <= b,
            *x = d;
            [] => 0.0,
            [low @ .., x, y] => ((*y as u128) << 64 | *x as u128) as f64 * 2f64.powi(64 * low.len().min(17) as i32),
            [x] => *x as f64,
            _ => long_div(self.digits(), o.digits()),
            _ if !o.le(self) => (Small(0), self.clone()),
            c = (t >> 64) as u64 + under as u64;
            for (z, &x) in r[i..].iter_mut().zip(a) { let t = x as u128 * y as u128 + *z as u128 + c as u128; *z = t as u64; c = (t >> 64) as u64 }
            if high { put(&q, tens, pad, s) }
            if n >> i & 1 == 1 { r = r.mul(&odd) }
            let (d, under) = x.overflowing_sub(t as u64);
            let (q, r) = x.divmod(t);
            let high = pad || !q.is_zero();
            let mut c = 0;
            let Some((t, tens)) = tens.split_last() else {
            let t = g * y as u128 + c as u128;
            put(&r, tens, high, s)
            r = r.mul(&r);
            r[i + a.len()] = c;
            };
        *x = (t / d as u128) as u64;
        // Factors of two are shifted in at the end.
        // The guess is right or one too high.
        /// Writes x, which is below 10^(19 * 2^tens.len()); pad fills that width with zeros.
        add_to(&mut r[h..], trim(&mid));
        Big::make((0..d.len()).map(|i| d[i] >> s | d.get(i + 1).map_or(0, |x| x << 1 << (63 - s))).collect())
        Big::make(r)
        fn put(x: &Big, tens: &[Big], pad: bool, s: &mut String) {
        for (i, &y) in b.iter().enumerate() {
        for (i, part) in a.chunks(b.len()).enumerate() { add_to(&mut r[i * b.len()..], &product(part, b)); }
        for (x, &y) in w.iter_mut().zip(v) {
        for i in (0..32 - n.leading_zeros()).rev() {
        if let (Small(a), Small(b)) = (self, o) { Big::wide(*a as u128 * *b as u128) } else { Big::make(product(self.digits(), o.digits())) }
        if let (Small(a), Small(b)) = (self, o) { Big::wide(*a as u128 + *b as u128) } else { Large(sum(self.digits(), o.digits())) }
        if let (Small(a), Small(b)) = (self, o) { return Small(a.saturating_sub(*b)) }
        if let Small(a) = self { return Small(if n < 64 { a >> n } else { 0 }) }
        if let Small(x) = self { return x.to_string() }
        if self.is_zero() { return Small((n == 0) as u64) }
        if self.le(o) { return Small(0) }
        if v.len() > 1 { Large(v) } else { Small(v.first().copied().unwrap_or(0)) }
        if w[n] < c { g -= 1; add_to(&mut w[..n], v); }
        let ((a0, a1), (b0, b1)) = (a.split_at(h), b.split_at(h));
        let (d, s) = (self.digits().get(n / 64..).unwrap_or(&[]), n % 64);
        let (low, high, mut mid) = (product(a0, b0), product(a1, b1), product(&sum(a0, a1), &sum(b0, b1)));
        let (mut tens, mut t, mut s) = (vec![], Small(TEN_19), String::new());
        let (odd, mut r) = (self.shr(twos), Small(1));
        let d = self.digits();
        let h = a.len() / 2;
        let mut c = 0;
        let mut g = (top / v1).min(u64::MAX as u128);
        let mut r = self.digits().to_vec();
        let mut rest = top - g * v1;
        let t = (r as u128) << 64 | *x as u128;
        let top = (w[n] as u128) << 64 | w[n - 1] as u128;
        let twos = z * 64 + d[z].trailing_zeros() as usize;
        let w = &mut u[j..=j + n];
        let z = d.iter().take_while(|&&x| x == 0).count();
        match (self, o) {
        match (self, o) {
        match self { Small(0) => Small(0), Small(a) if n < 64 => Big::wide((*a as u128) << n), _ => Big::make(shifted(self.digits(), n)) }
        match self.digits() {
        put(self, &tens, false, &mut s);
        q[j] = g as u64;
        r = (t as u64).wrapping_sub(x.wrapping_mul(d));
        r.shl(twos * n as usize)
        r[..2 * h].copy_from_slice(&low);
        r[2 * h..].copy_from_slice(&high);
        s
        sub_from(&mut mid, trim(&high));
        sub_from(&mut mid, trim(&low));
        sub_from(&mut r, o.digits());
        v.truncate(trim(&v).len());
        w[n] = 0;
        while rest >> 64 == 0 && g * v2 > (rest << 64 | w[n - 2] as u128) { g -= 1; rest += v1 }
        while t.le(self) { let next = t.mul(&t); tens.push(std::mem::replace(&mut t, next)) }
        }
        }
        }
        }
        }
        }
        }
    #[inline]
    #[inline] fn digits(&self) -> &[u64] { match self { Small(0) => &[], Small(x) => std::slice::from_ref(x), Large(v) => v } }
    #[inline] fn small64(&self) -> Option<u64> { if let Small(x) = self { Some(*x) } else { None } }
    #[inline] fn wide(x: u128) -> Big { if x >> 64 == 0 { Small(x as u64) } else { Large(vec![x as u64, (x >> 64) as u64]) } }
    #[inline] pub fn is_zero(&self) -> bool { matches!(self, Small(0)) }
    #[inline] pub fn of(n: u32) -> Big { Small(n as u64) }
    #[inline] pub fn small(&self) -> Option<u32> { self.small64()?.try_into().ok() }
    (Big::make(q), Big::make(u).shr(s as usize))
    /// 0 if o is the larger.
    /// As in Lean, division by 0 gives 0 and leaves the dividend.
    /// From digits of 32 bits, the lowest first.
    /// Infinity where the number is too large.
    c
    fn decimal(&self) -> String {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.decimal()) }
    fn make(mut v: Vec<u64>) -> Big {
    for &x in a { r.push(x << s | c); c = x >> 1 >> (63 - s) }
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_add(y); let (s, q) = s.overflowing_add(c as u64); *x = s; c = p | q }
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_sub(y); let (s, q) = s.overflowing_sub(c as u64); *x = s; c = p | q }
    for j in (0..q.len()).rev() {
    for x in a.iter_mut().rev() {
    for x in high { if !c { break } (*x, c) = x.overflowing_add(1) }
    for x in high { if !c { break } (*x, c) = x.overflowing_sub(1) }
    if add_to(&mut r, b) { r.push(1) }
    if b.len() < 40 {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let (low, high) = a.split_at_mut(b.len());
    let (low, high) = a.split_at_mut(b.len());
    let (mut r, s, mut c) = (Vec::with_capacity(n / 64 + a.len() + 1), n % 64, 0);
    let (mut u, v) = (shifted(a, s as usize), shifted(b, s as usize));
    let (n, s) = (b.len(), b[b.len() - 1].leading_zeros());
    let (v, v1, v2) = (&v[..n], v[n - 1] as u128, v[n - 2] as u128);
    let mut c = false;
    let mut c = false;
    let mut q = vec![0; a.len() - n + 1];
    let mut r = 0;
    let mut r = vec![0; a.len() + b.len()];
    let mut r = Vec::with_capacity(a.len() + 1);
    pub fn add(&self, o: &Big) -> Big {
    pub fn approx(&self) -> f64 {
    pub fn divmod(&self, o: &Big) -> (Big, Big) {
    pub fn le(&self, o: &Big) -> bool {
    pub fn mul(&self, o: &Big) -> Big {
    pub fn of_words(ws: &[u32]) -> Big { Big::make(ws.chunks(2).map(|w| w[0] as u64 | (w.get(1).copied().unwrap_or(0) as u64) << 32).collect()) }
    pub fn pow(&self, n: u32) -> Big {
    pub fn pred(&self) -> Option<Big> { (!self.is_zero()).then(|| self.sub(&Small(1))) }
    pub fn shl(&self, n: usize) -> Big {
    pub fn shr(&self, n: usize) -> Big {
    pub fn sub(&self, o: &Big) -> Big {
    r
    r
    r
    r
    r.extend_from_slice(a);
    r.push(c);
    r.resize(n / 64, 0);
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
    } else if a.len() >= 2 * b.len() {
    } else {
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Natural numbers of any size, for Lean's numerals.
//! The kernel computes with them as Lean's does, and the printer writes them in decimal.
/// a * 2^n, with one digit to spare at the top.
/// a += b; the carry out of a is returned. a is at least as long as b.
/// a -= b, for a >= b.
/// a /= d; the remainder is returned.
/// a.len() + b.len() digits; by Karatsuba's method where both are long.
/// Long division (Knuth's algorithm D), for a >= b and b of two digits or more.
/// Small below 2^64. Else Large, in digits of 64 bits, the lowest first and the highest not 0.
/// The highest power of ten in one digit.
const TEN_19: u64 = 10_000_000_000_000_000_000;
fn add_to(a: &mut [u64], b: &[u64]) -> bool {
fn long_div(a: &[u64], b: &[u64]) -> (Big, Big) {
fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
fn shifted(a: &[u64], n: usize) -> Vec<u64> {
fn short_div(a: &mut [u64], d: u64) -> u64 {
fn sub_from(a: &mut [u64], b: &[u64]) {
fn sum(a: &[u64], b: &[u64]) -> Vec<u64> {
fn trim(mut a: &[u64]) -> &[u64] { while let [r @ .., 0] = a { a = r } a }
impl Big {
impl std::fmt::Display for Big {
pub enum Big { Small(u64), Large(Vec<u64>) }
use Big::*;
use std::cmp::Ordering;
}
}
}
}
}
}
}
}
}
