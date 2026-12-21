// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The allocator of the antt that the bootstrap builds. With musl's, antt is many times slower.
//!
//! Each thread keeps a few free blocks of each size, and trades them in batches with shared spans.
//! A span holds blocks of one size. Once they are all free, it can take another size.

#[cfg(test)]
#[path = "allocator/tests.rs"]
mod tests;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr::{self, null_mut};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// A larger block comes from libc, which maps it.
const LARGEST: usize = 1 << 20;
const CLASSES: usize = class_of_size(LARGEST) + 1;
const SMALLEST_SPAN: usize = 1 << 16;
const SPAN_SIZES: usize = pool_of(span_size(LARGEST)) + 1;
const CHUNK: usize = 1 << 26;
/// A thread keeps no larger block, and a span holds fewer of them.
const KEPT_UP_TO: usize = 1 << 15;
/// A pool keeps the pages of this many bytes of spans.
const POOLED: usize = 1 << 23;

/// The sizes go up by 16 to 128, and then by four steps to each doubling.
const fn class_of_size(size: usize) -> usize {
    let last = size - 1;
    if last < 128 {
        return last / 16;
    }

    let shift = last.ilog2() as usize - 2;
    4 * (shift - 4) + (last >> shift)
}

const fn size_of_class(class: usize) -> usize {
    if class < 8 { 16 * (class + 1) } else { (class % 4 + 5) << (class / 4 + 3) }
}

/// A block whose size is a power of two is aligned to that size, and any other to 16.
#[inline]
fn class_of(layout: Layout) -> Option<usize> {
    let size = if layout.align() <= 16 { layout.size() } else { layout.size().max(layout.align()).next_power_of_two() };
    (size <= LARGEST).then(|| class_of_size(size))
}

const fn span_size(block_size: usize) -> usize {
    let size = (if block_size > KEPT_UP_TO { 4 } else { 16 } * block_size).next_power_of_two();
    if size < SMALLEST_SPAN { SMALLEST_SPAN } else { size }
}

const fn pool_of(span_size: usize) -> usize {
    (span_size / SMALLEST_SPAN).ilog2() as usize
}

/// How many blocks a thread takes or gives back at once.
fn batch(class: usize) -> usize {
    ((1 << 15) / size_of_class(class)).clamp(1, 256)
}

/// How many blocks a thread may keep after it has given a batch back.
fn room_after_giving(class: usize) -> usize {
    if size_of_class(class) > KEPT_UP_TO { 0 } else { batch(class) }
}

/// A free block.
struct Block {
    next: *mut Block,
}

/// A span is aligned to its size. Its blocks come first, and this last.
struct Span {
    free: *mut Block,
    /// The first block that was never handed out.
    fresh: *mut u8,
    /// How many blocks are out, counting those that threads keep.
    used: usize,
    previous: *mut Span,
    next: *mut Span,
}

/// The spans of one class that have a block to give.
#[repr(align(128))]
struct Open(*mut Span);

/// The unused memory for spans of one size.
struct Pool {
    /// Spans that still have their pages, and how many.
    spans: *mut Block,
    count: usize,
    released: *mut Block,
    fresh: *mut u8,
    left: usize,
}

// SAFETY: what they point to is touched only under their locks.
unsafe impl Send for Open {}
unsafe impl Send for Pool {}

// A thread locks a pool only while it holds a class, and never two of either.
static OPEN: [Mutex<Open>; CLASSES] = [const { Mutex::new(Open(null_mut())) }; CLASSES];
static POOLS: [Mutex<Pool>; SPAN_SIZES] =
    [const { Mutex::new(Pool { spans: null_mut(), count: 0, released: null_mut(), fresh: null_mut(), left: 0 }) }; SPAN_SIZES];

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

unsafe extern "C" {
    fn mmap(at: *mut u8, length: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn madvise(at: *mut u8, length: usize, advice: i32) -> i32;
}

const READ_WRITE: i32 = 3;
const PRIVATE_ANONYMOUS: i32 = 0x22;
const DONT_NEED: i32 = 4;

impl Pool {
    fn take(&mut self, size: usize) -> *mut u8 {
        if !self.spans.is_null() {
            let span = self.spans;
            self.spans = unsafe { (*span).next };
            self.count -= 1;
            return span.cast();
        }

        if !self.released.is_null() {
            let span = self.released;
            self.released = unsafe { (*span).next };
            return span.cast();
        }

        if self.left == 0 {
            let start = unsafe { mmap(null_mut(), CHUNK + size, READ_WRITE, PRIVATE_ANONYMOUS, -1, 0) };
            if start.addr() == usize::MAX {
                return null_mut();
            }
            self.fresh = start.map_addr(|at| at.next_multiple_of(size));
            self.left = CHUNK;
        }

        let span = self.fresh;
        self.fresh = span.wrapping_add(size);
        self.left -= size;
        span
    }

    /// Linux gets the pages back once the pool has enough.
    unsafe fn give(&mut self, start: *mut u8, size: usize) {
        let list = if self.count * size < POOLED {
            self.count += 1;
            &mut self.spans
        } else {
            unsafe { madvise(start, size, DONT_NEED) };
            &mut self.released
        };

        unsafe { start.cast::<Block>().write(Block { next: *list }) };
        *list = start.cast();
    }
}

/// The start of the span of this size around a block, and its record.
fn span_around(block: *mut u8, size: usize) -> (*mut u8, *mut Span) {
    let start = block.map_addr(|at| at & !(size - 1));
    (start, start.wrapping_add(size - size_of::<Span>()).cast())
}

fn capacity(block_size: usize) -> usize {
    (span_size(block_size) - size_of::<Span>()) / block_size
}

impl Open {
    unsafe fn link(&mut self, span: *mut Span) {
        unsafe {
            (*span).previous = null_mut();
            (*span).next = self.0;
            if !self.0.is_null() {
                (*self.0).previous = span;
            }
        }
        self.0 = span;
    }

    unsafe fn unlink(&mut self, span: *mut Span) {
        unsafe {
            let Span { previous, next, .. } = *span;
            if previous.is_null() { self.0 = next } else { (*previous).next = next }
            if !next.is_null() {
                (*next).previous = previous;
            }
        }
    }

    /// Gives a list of `wanted` blocks and its length, which is less only if memory ran out.
