// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `const { .. }`.

const fn triangle(rows: u8) -> u8 {
    rows * (rows + 1) / 2
}

fn kept() -> &'static u8 {
    &const { triangle(4) }
}

pub fn check() {
    const { assert!(triangle(3) == 6) };
