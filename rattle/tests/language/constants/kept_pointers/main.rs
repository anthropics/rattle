












            Holder(&(10 / NONE_LEFT))
            Holder(ptr::null())
        Holder(same)
        if NONE_LEFT > 0 {
        let first = &PAIR.0;
        let nothing: &mut [u8] = &mut [];
        let same = first;
        Writer(nothing.as_mut_ptr())
        }
        } else {
    black_box(&[u64::MAX >> 8; 64]).iter().sum()
    const {
    const {
    const {
    const { Holder(&(1 + 2)) }
    const { Holder(&(2u8 as u32 * 3) as *const u32 as *const u8) }
    let (sum, cast, first, product) = (sum(), cast(), through_variables(), PRODUCT);
    number + 1
    overwrite();
    println!("{} {}", empty().0.is_null(), guarded().0.is_null());
    unsafe { println!("{} {} {} {}", *sum.0, *cast.0, *first.0, *product.0) };
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A constant's value keeps a raw pointer to what it borrows.
/// A branch that isn't taken isn't computed.
/// Writes over the frames that have been left.
const fn next(number: u32) -> u32 {
const NONE_LEFT: u32 = 0;
const PAIR: (u32, u32) = (next(1), 3);
const PRODUCT: Holder<u32> = Holder(&(4 * 5));
fn cast() -> Holder<u8> {
fn empty() -> Writer {
fn guarded() -> Holder<u32> {
fn main() {
fn overwrite() -> u64 {
fn sum() -> Holder<u32> {
fn through_variables() -> Holder<u32> {
struct Holder<T>(*const T);
struct Writer(*mut u8);
use std::hint::black_box;
use std::ptr;
}
}
}
}
}
}
}
}
