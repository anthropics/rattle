// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `const` initializer gets the compiler's NaN, whose sign bit is clear.

use std::cell::{Cell, RefCell};
use std::fmt::Debug;
use std::sync::atomic::{AtomicU8, Ordering};

const fn nan(zero: f64) -> f64 {
    zero / zero
}

const fn sign(zero: f64) -> usize {
    (nan(zero).to_bits() >> 63) as usize
}

const fn at(index: usize) -> u8 {
    [1, 2][index]
}

struct Parts {
    next: Cell<usize>,
    empty: RefCell<Vec<u8>>,
    bits: [Cell<u64>; 2],
}

struct Step(fn(u8) -> u8);
