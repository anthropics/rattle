





    ((zero / zero).to_bits() >> 63) as usize
    (String::new(), nan_sign(zero))
    const { (String::new(), nan_sign(0.0)) }
    const { named_sign(0.0) }
    const { nan_sign(0.0) }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each use of a `const` block whose value isn't `Copy` runs it, with the processor's NaNs. Only a call
//! that gives a number is computed once.
const fn named_sign(zero: f64) -> (String, usize) {
const fn nan_sign(zero: f64) -> usize {
fn fixed() -> usize {
fn fixed_part() -> (String, usize) {
fn varies() -> (String, usize) {
}
}
}
}
}
