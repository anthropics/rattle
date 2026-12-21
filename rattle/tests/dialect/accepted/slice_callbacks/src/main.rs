// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method in an impl of the crate's own trait for a slice may take a function pointer.

trait Scored {
    fn score(&self, points: fn(u8) -> u32) -> u32;
}

impl Scored for [u8] {
    fn score(&self, points: fn(u8) -> u32) -> u32 {
        let mut total = 0;
        for &die in self {
            total += points(die);
