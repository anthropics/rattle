// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant that names such a function waits for its real type, and then runs like any other.

fn numbers() -> impl Iterator<Item = u8> {
    (0..3).map(|it: u8| it + 1)
}

struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {}
}

const FINE: u8 = {
    let _make = numbers;
    3
};

const OVERFLOWS: u8 = FINE + 254;

const OUT_OF_RANGE: &str = {
