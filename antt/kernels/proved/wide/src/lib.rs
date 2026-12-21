// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trusted: arithmetic past one word, by num-bigint. Its model is `wide.arith` in the proof.
#![forbid(unsafe_code)]
use num_bigint::BigUint;

/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
#[inline(never)]
pub fn successor(n: u8) -> u8 {
    n + 1
}

fn number(limbs: &[u64]) -> BigUint {
    BigUint::new(
        (0..2 * limbs.len())
            .map(|k| (limbs[k / 2] >> (k % 2 * 32)) as u32)
            .collect(),
    )
}

/// The numbers are limbs, the lowest first; the answer's last limb is not zero.
#[inline(never)]
pub fn arith(op: u8, a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b, zero) = (number(a), number(b), BigUint::ZERO);
    let count = u32::try_from(&b);
    let twos = b.trailing_zeros().filter(|k| k + 1 == b.bits());
    let n = match (op, twos) {
        (1, _) => a + b,
