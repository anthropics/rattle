// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant's value keeps a raw pointer to what it borrows.

use std::hint::black_box;
use std::ptr;

struct Holder<T>(*const T);

struct Writer(*mut u8);

const fn next(number: u32) -> u32 {
    number + 1
}

const PAIR: (u32, u32) = (next(1), 3);
const NONE_LEFT: u32 = 0;
const PRODUCT: Holder<u32> = Holder(&(4 * 5));

/// Writes over the frames that have been left.
fn overwrite() -> u64 {
    black_box(&[u64::MAX >> 8; 64]).iter().sum()
}

fn sum() -> Holder<u32> {
    const { Holder(&(1 + 2)) }
}

fn cast() -> Holder<u8> {
    const { Holder(&(2u8 as u32 * 3) as *const u32 as *const u8) }
}

