





        return usize::MAX;
    (*a, *c) = unsafe { reserve(a.task == 0, a.size) };
    // SAFETY: `mmap` gave it, at this size.
    // SAFETY: no arena is empty.
    // SAFETY: the contract passes from the old arena to the new.
    0
    0
    if len > 1 << 21 {
    Layout::from_size_align(len, 1 << 12).expect("a size")
    unsafe { alloc(layout(len)) }.expose_provenance()
    unsafe { dealloc(std::ptr::with_exposed_provenance_mut(at), layout(len)) };
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! that was not written and of a node that has ended.
//! What stands for the system's calls under Miri. Memory is not zeroed, and a reset frees it, so Miri sees each read of a word
fn layout(len: usize) -> Layout {
pub fn move_away(a: &mut Arena, c: &mut Cells) {
pub unsafe fn madvise(_: usize, _: usize, _: i32) -> i32 {
pub unsafe fn mmap(_: usize, len: usize, _: i32, _: i32, _: i32, _: i64) -> usize {
pub unsafe fn munmap(at: usize, len: usize) -> i32 {
use std::alloc::{Layout, alloc, dealloc};
use super::{Arena, Cells, reserve};
}
}
}
}
}
