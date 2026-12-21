// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Discriminants of 2^63 and more.

#[repr(u64)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Apart {
    One = 1,
    High = 1 << 63,
    Next,
    Most = u64::MAX,
    Zero = 0,
}

#[repr(u64)]
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
enum Across {
    Below = (1 << 63) - 1,
    At,
    Above,
}

#[repr(usize)]
#[derive(Clone, Copy)]
enum Last {
    But = usize::MAX - 1,
    End,
}

#[repr(u64)]
enum Held {
    Byte(u8) = u64::MAX,
    Nothing = 0,
}

#[inline(never)]
fn place(it: Apart) -> u8 {
    match it {
        Apart::High => 1,
        Apart::Most => 2,
        Apart::One => 3,
        _ => 4,
