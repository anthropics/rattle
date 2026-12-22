










        _ => 4,
        Apart::High => 1,
        Apart::Most => 2,
        Apart::One => 3,
        None => 9,
        println!("{:?} {} {:?}", it, place(it), casts(it));
        println!("{:?} {}", across(it), it < Across::At);
        println!("{}", byte(&it));
        Some(Held::Byte(byte)) => *byte,
        Some(Held::Nothing) => 0,
    (it as u64, it as i64, it as u8)
    (it as u64, matches!(it, Across::At))
    Above,
    all.sort();
    At,
    Below = (1 << 63) - 1,
    But = usize::MAX - 1,
    Byte(u8) = u64::MAX,
    End,
    for it in [Across::Below, Across::At, Across::Above] {
    for it in [Some(Held::Byte(3)), Some(Held::Nothing), None] {
    for it in all {
    High = 1 << 63,
    it as usize
    let mut all = [Apart::Most, Apart::High, Apart::Zero, Apart::Next, Apart::One];
    match it {
    match it {
    Most = u64::MAX,
    Next,
    Nothing = 0,
    One = 1,
    println!("{:?}", [Some(Apart::Most), None, Some(Apart::Zero)]);
    println!("{} {}", last(Last::But), last(Last::End));
    println!("{}", std::mem::size_of::<Option<Apart>>());
    Zero = 0,
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[repr(u64)]
#[repr(u64)]
#[repr(u64)]
#[repr(usize)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Discriminants of 2^63 and more.
enum Across {
enum Apart {
enum Held {
enum Last {
fn across(it: Across) -> (u64, bool) {
fn byte(it: &Option<Held>) -> u8 {
fn casts(it: Apart) -> (u64, i64, u8) {
fn last(it: Last) -> usize {
fn main() {
fn place(it: Apart) -> u8 {
}
}
}
}
}
}
}
}
}
}
