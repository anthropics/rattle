// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's constants, which are methods here.

trait Packed {
    const BYTES: usize;
    const BOUNDS: [u8; 2] = [0, 1 << 4];
    const UNIT: &'static str = "byte";
    const VERSION: u8 = 3;
}

impl Packed for u16 {
    const BYTES: usize = 1 + 1;
}

impl<T: Packed> Packed for Option<T> {
    const BYTES: usize = T::BYTES;
    const UNIT: &'static str = "octet";
}

struct Revised<const N: u8>;

