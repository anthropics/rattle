// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation against `num-bigint`, at numbers around the edges of the two forms and at random ones.

use super::Int;
use num_bigint::{BigInt, Sign};

fn wide(n: &Int) -> BigInt {
    let sign = if n.is_neg() { Sign::Minus } else { Sign::Plus };
    BigInt::from_bytes_le(sign, &n.to_le_bytes())
}

fn ours(n: &BigInt) -> Int {
    Int::from_le_bytes(n.sign() == Sign::Minus, &n.magnitude().to_bytes_le())
}

/// Powers of 2 with their neighbors, numbers whose limbs are all ones or all zeros, and random ones of up to six limbs; each with both signs.
fn samples() -> Vec<BigInt> {
    let mut seed = 1u64;
    let mut next = || {
        seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        seed ^ seed >> 29
    };
    let mut all = Vec::from_iter((0..4).map(BigInt::from));
    for k in [7, 31, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192, 256] {
        all.extend([-1, 0, 1].map(|by| (BigInt::from(1) << k) + by));
    }
    for limbs in (1..=6).cycle().take(36) {
        let mut limb = || [0, u64::MAX, 1 << 63, next(), next()][next() as usize % 5];
        all.push((0..limbs).fold(BigInt::ZERO, |n, _| (n << 64) + limb()));
    }
    all.extend(all.clone().into_iter().map(|n| -n));
    all
}

fn floor(a: &BigInt, d: &BigInt) -> BigInt {
    let (q, r) = (a / d, a % d);
    match r.sign() != Sign::NoSign && r.sign() != d.sign() {
        true => q - 1,
        false => q,
    }
}

#[test]
fn one_number() {
    for n in samples() {
        let it = ours(&n);
        assert_eq!((wide(&it), it.to_string()), (n.clone(), n.to_string()));
        assert_eq!(it.to_i128(), i128::try_from(&n).ok());
        assert_eq!(u64::from(it.bits()), n.bits());
        assert_ne!(it.to_le_bytes().last(), Some(&0));
