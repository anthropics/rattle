// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A boxed array stays in its block when it becomes a slice or an iterator.

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

#[repr(align(64))]
struct Aligned(u8);

fn coerced<T, const N: usize>(array: Box<[T; N]>) -> Box<[T]> {
    let before = array.as_ptr();
    let slice: Box<[T]> = array;
    println!("{} {}", slice.len(), slice.as_ptr() == before);
    slice
