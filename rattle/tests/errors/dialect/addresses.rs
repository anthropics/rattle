// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No address becomes part of a constant.

use std::ptr::{self, NonNull};

static SEVEN: u64 = 7;
static PAIR: [&u64; 2] = [&SEVEN, &SEVEN];

const WHOLE: usize = unsafe { *(&PAIR[0] as *const &u64 as *const usize) };
const BYTE: u8 = unsafe { *(&PAIR[0] as *const &u64 as *const u8) };

#[derive(Clone, Copy)]
#[repr(i64)]
enum Tag {
    Zero = 0,
    Least = i64::MIN,
