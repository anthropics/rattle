// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic call's result is lent as a slice, whatever kind of sequence it is.

use std::fmt::Debug;
use std::hint::black_box;

fn size(bytes: &[u8]) -> usize {
    bytes.len()
}

fn zero(bytes: &mut [u8]) -> usize {
    bytes[0] = 0;
    bytes.len()
}

fn same<T>(it: T) -> T {
    it
}

fn either<T>(first: T, second: T, is_first: bool) -> T {
    if is_first { first } else { second }
}
