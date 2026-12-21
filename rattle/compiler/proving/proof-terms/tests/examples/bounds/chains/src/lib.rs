// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chains of iterator adapters. The last reaches antt's step limit unless a call's proof is about linear.

pub fn zipped() -> Vec<(u64, char)> {
    [40, 10].into_iter().zip('a'..).map(|(number, letter)| (number, letter)).collect()
}

pub fn bytes(size: usize) -> Vec<u8> {
    std::iter::repeat_with(|| 1u64).flat_map(u64::to_le_bytes).take(size).collect()
