




    *room.write(1) += 1;
    let mut room = MaybeUninit::uninit();
    println!("{BYTES:?} {ONE} {FULL} {ZEROS:?} {WRITTEN:?}");
    unsafe { (*room.assume_init_ref(), room.assume_init_read()) }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Raw memory in constants.
const BYTES: [u8; 4] = unsafe { transmute(0x0403_0201u32) };
const FULL: u32 = unsafe { MaybeUninit::new(7).assume_init() };
const ONE: f32 = unsafe { transmute(0x3f80_0000u32) };
const WRITTEN: (u8, u8) = {
const ZEROS: ([u16; 2], u8) = unsafe { (MaybeUninit::zeroed().assume_init(), zeroed()) };
fn main() {
use std::mem::{MaybeUninit, transmute, zeroed};
}
};
