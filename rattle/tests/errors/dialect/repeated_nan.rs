// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each use of a constant that holds an empty `String` runs its body, with the processor's NaNs.

const fn nan_sign(zero: f64) -> usize {
    ((zero / zero).to_bits() >> 63) as usize
}

const SIGN: usize = nan_sign(0.0);
const FIXED: (String, usize, f64) = (String::new(), SIGN, f64::NAN);
const VARIES: (String, usize) = (String::new(), nan_sign(0.0));

trait Signed {
    const SIGN: usize;
}

impl Signed for u8 {
