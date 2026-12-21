// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unsafe views of slices and strings.

use std::ffi::CString;

#[repr(align(16))]
struct Aligned([u8; 40]);

fn lengths<T, U>(elements: &[T]) -> (usize, usize, usize) {
    let (before, middle, after) = unsafe { elements.align_to::<U>() };
    (before.len(), middle.len(), after.len())
}

fn aligned() {
    let mut block = Aligned(std::array::from_fn(|index| index as u8));
    for (start, end) in [(0, 0), (0, 40), (1, 3), (1, 8), (3, 29), (8, 15)] {
        let bytes = &block.0[start..end];
        println!("{:?} {:?} {:?}", lengths::<u8, u64>(bytes), lengths::<u8, [u16; 3]>(bytes), lengths::<u8, ()>(bytes));
    }

