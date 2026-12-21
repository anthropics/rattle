



            .collect(),
            .map(|k| (limbs[k / 2] >> (k % 2 * 32)) as u32)
        (0..2 * limbs.len())
        (1, _) => a + b,
        (10, _) => a & b,
        (11, _) => a | b,
        (12, _) => a ^ b,
        (13, _) => a << count.unwrap(),
        (13, _) if a == zero => zero,
        (14, _) => a >> count.unwrap(),
        (14, _) if b >= a.bits().into() => zero,
        (15, _) => a.bits().saturating_sub(1).into(),
        (2, _) => a * b,
        (2, Some(k)) => a << k,
        (3, _) => a - b,
        (3, _) if a < b => zero,
        (4, _) => a / b,
        (4, _) if b == zero => zero,
        (4, Some(k)) => a >> k,
        (5, _) => a % b,
        (5, _) if b == zero => a,
        (5, Some(_)) => a & (b - 1u8),
        (6, _) => (u8::from(a >= b) + u8::from(a > b)).into(),
        (7, _) => a.pow(count.unwrap()),
        (7, _) if a == 2u8.into() => BigUint::from(1u8) << count.unwrap(),
        (7, _) if a.bits() <= 1 && b != zero => a,
        (8, _) => a.min(b),
        (9, _) => a.max(b),
        _ => zero,
    )
    BigUint::new(
    let (a, b, zero) = (number(a), number(b), BigUint::ZERO);
    let count = u32::try_from(&b);
    let n = match (op, twos) {
    let twos = b.trailing_zeros().filter(|k| k + 1 == b.bits());
    n + 1
    n.to_u64_digits()
    };
#![forbid(unsafe_code)]
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Trusted: arithmetic past one word, by num-bigint. Its model is `wide.arith` in the proof.
/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
/// The numbers are limbs, the lowest first; the answer's last limb is not zero.
fn number(limbs: &[u64]) -> BigUint {
pub fn arith(op: u8, a: &[u64], b: &[u64]) -> Vec<u64> {
pub fn successor(n: u8) -> u8 {
use num_bigint::BigUint;
}
}
}
