
























































                        break;
                        ptr::copy_nonoverlapping(block, moved, layout.size().min(size));
                        self.dealloc(block, layout);
                    (*span).free = (*block).next;
                    (*span).fresh = (*span).fresh.add(block_size);
                    block = (*span).fresh.cast();
                    if !moved.is_null() {
                    if start.is_null() {
                    let (_, span) = span_around(start, size);
                    let moved = self.alloc(wanted);
                    let start = lock(&POOLS[pool_of(size)]).take(size);
                    lock(&POOLS[pool_of(size)]).give(start, size);
                    moved
                    self.link(span);
                    self.link(span);
                    self.unlink(span);
                    self.unlink(span);
                    span.write(Span { free: null_mut(), fresh: start, used: 0, previous: null_mut(), next: null_mut() });
                    unsafe { lock(&OPEN[class]).give(size_of_class(class), blocks, usize::MAX) };
                    }
                    }
                (*block).next = (*span).free;
                (*next).previous = previous;
                (*self.0).previous = span;
                (*span).free = block;
                (*span).used += 1;
                (*span).used -= 1;
                (None, None) => System.realloc(block, layout, size),
                (old, new) if old == new => block,
                *end = block;
                0 => spill(class),
                _ => {
                block = next;
                block.write_bytes(0, layout.size());
                count += 1;
                count -= 1;
                end = &raw mut (*block).next;
                if !blocks.is_null() {
                if (*span).used == 0 {
                if (*span).used == capacity {
                if (*span).used == capacity {
                if block.is_null() {
                if self.0.is_null() {
                kept.room.set(0);
                let (start, span) = span_around(block.cast(), size);
                let blocks = kept.blocks.replace(null_mut());
                let mut block = (*span).free;
                let next = (*block).next;
                let span = self.0;
                return null_mut();
                return refill(class);
                return System.alloc_zeroed(layout);
                room => kept.room.set(room - 1),
                }
                }
                }
                }
                }
                }
                }
                } else {
            &mut self.released
            &mut self.spans
            (*span).next = self.0;
            (*span).previous = null_mut();
            *end = null_mut();
            all[class].blocks.set(unsafe { (*first).next });
            all[class].room.set((2 * room_after_giving(class)).saturating_sub(count - 1));
            block
            block.cast()
            for (class, kept) in all.iter().enumerate() {
            if !block.is_null() {
            if !next.is_null() {
            if !self.0.is_null() {
            if block.is_null() {
            if class_of(layout).is_none() {
            if previous.is_null() { self.0 = next } else { (*previous).next = next }
            if start.addr() == usize::MAX {
            kept.blocks.set(block.cast());
            kept.blocks.set(unsafe { (*block).next });
            kept.room.set(kept.room.get() + 1);
            let block = kept.blocks.get();
            let block = self.alloc(layout);
            let kept = &all[class];
            let kept = &all[class];
            let span = self.released;
            let span = self.spans;
            let Span { previous, next, .. } = *span;
            let start = unsafe { mmap(null_mut(), CHUNK + size, READ_WRITE, PRIVATE_ANONYMOUS, -1, 0) };
            let wanted = Layout::from_size_align_unchecked(size, layout.align());
            match (class_of(layout), class_of(wanted)) {
            match kept.room.get() {
            return span.cast();
            return span.cast();
            self.count += 1;
            self.count -= 1;
            self.fresh = start.map_addr(|at| at.next_multiple_of(size));
            self.left = CHUNK;
            self.released = unsafe { (*span).next };
            self.spans = unsafe { (*span).next };
            unsafe { block.cast::<Block>().write(Block { next: kept.blocks.get() }) };
            unsafe { madvise(start, size, DONT_NEED) };
            while count < wanted {
            while count > 0 && !block.is_null() {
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
            }
        (first, count)
        *list = start.cast();
        block
        if !self.released.is_null() {
        if !self.spans.is_null() {
        if self.left == 0 {
        kept.blocks.set(unsafe { lock(&OPEN[class]).give(size_of_class(class), kept.blocks.get(), batch(class) + 1) });
        kept.room.set(room);
        KEPT.with(|all| {
        KEPT.with(|all| {
        KEPT.with(|all| {
        KEPT.with(|all| {
        let (size, capacity) = (span_size(block_size), capacity(block_size));
        let (size, capacity) = (span_size(block_size), capacity(block_size));
        let kept = &all[class];
        let list = if self.count * size < POOLED {
        let mut count = 0;
        let mut end = &raw mut first;
        let mut first = null_mut();
        let Some(class) = class_of(layout) else { return unsafe { System.alloc(layout) } };
        let Some(class) = class_of(layout) else { return unsafe { System.dealloc(block, layout) } };
        let span = self.fresh;
        return last / 16;
        self.0 = span;
        self.fresh = span.wrapping_add(size);
        self.left -= size;
        span
        unsafe {
        unsafe {
        unsafe {
        unsafe {
        unsafe {
        unsafe {
        unsafe { start.cast::<Block>().write(Block { next: *list }) };
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
        });
        });
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ((1 << 15) / size_of_class(class)).clamp(1, 256)
    (size <= LARGEST).then(|| class_of_size(size))
    (span_size / SMALLEST_SPAN).ilog2() as usize
    (span_size(block_size) - size_of::<Span>()) / block_size
    (start, start.wrapping_add(size - size_of::<Span>()).cast())
    // It has no destructor, so it can be used while its thread ends.
    /// Gives a list of `wanted` blocks and its length, which is less only if memory ran out.
    /// How many blocks are out, counting those that threads keep.
    /// How many more it may keep.
    /// Linux gets the pages back once the pool has enough.
    /// Spans that still have their pages, and how many.
    /// Takes back up to `count` blocks of a list, and gives the rest.
    /// The first block that was never handed out.
    4 * (shift - 4) + (last >> shift)
    [const { Mutex::new(Pool { spans: null_mut(), count: 0, released: null_mut(), fresh: null_mut(), left: 0 }) }; SPAN_SIZES];
    blocks: Cell<*mut Block>,
    count: usize,
    first.cast()
    fn drop(&mut self) {
    fn madvise(at: *mut u8, length: usize, advice: i32) -> i32;
    fn mmap(at: *mut u8, length: usize, protection: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    fn take(&mut self, size: usize) -> *mut u8 {
    free: *mut Block,
    fresh: *mut u8,
    fresh: *mut u8,
    if class < 8 { 16 * (class + 1) } else { (class % 4 + 5) << (class / 4 + 3) }
    if count > 0 && !is_ending {
    if last < 128 {
    if size < SMALLEST_SPAN { SMALLEST_SPAN } else { size }
    if size_of_class(class) > KEPT_UP_TO { 0 } else { batch(class) }
    KEEPER.try_with(|_| ()).is_err()
    KEPT.with(|all| {
    left: usize,
    let (first, count) = unsafe { lock(&OPEN[class]).take(size_of_class(class), wanted) };
    let is_ending = is_ending();
    let last = size - 1;
    let room = if is_ending() { 0 } else { room_after_giving(class) };
    let shift = last.ilog2() as usize - 2;
    let size = (if block_size > KEPT_UP_TO { 4 } else { 16 } * block_size).next_power_of_two();
    let size = if layout.align() <= 16 { layout.size() } else { layout.size().max(layout.align()).next_power_of_two() };
    let start = block.map_addr(|at| at & !(size - 1));
    let wanted = if is_ending { 1 } else { batch(class) };
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
    next: *mut Block,
    next: *mut Span,
    previous: *mut Span,
    released: *mut Block,
    room: Cell<usize>,
    spans: *mut Block,
    static KEPT: [Kept; CLASSES] = const { [const { Kept { blocks: Cell::new(null_mut()), room: Cell::new(0) } }; CLASSES] };
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
    unsafe fn give(&mut self, block_size: usize, mut block: *mut Block, mut count: usize) -> *mut Block {
    unsafe fn give(&mut self, start: *mut u8, size: usize) {
    unsafe fn link(&mut self, span: *mut Span) {
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
    unsafe fn take(&mut self, block_size: usize, wanted: usize) -> (*mut Block, usize) {
    unsafe fn unlink(&mut self, span: *mut Span) {
    used: usize,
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
    }
    }
    }
    });
#[cfg(test)]
#[cold]
#[cold]
#[inline]
#[path = "allocator/tests.rs"]
#[repr(align(128))]
// A thread locks a pool only while it holds a class, and never two of either.
// Copyright 2026 Anthropic PBC
// Inlined, these would touch memory that the optimizer takes to be outside the caller's block.
// SAFETY: what they point to is touched only under their locks.
// SPDX-License-Identifier: Apache-2.0
//!
//! A span holds blocks of one size. Once they are all free, it can take another size.
//! Each thread keeps a few free blocks of each size, and trades them in batches with shared spans.
//! The allocator of the antt that the bootstrap builds. With musl's, antt is many times slower.
/// A block whose size is a power of two is aligned to that size, and any other to 16.
/// A free block.
/// A larger block comes from libc, which maps it.
/// A pool keeps the pages of this many bytes of spans.
/// A span is aligned to its size. Its blocks come first, and this last.
/// A thread keeps no larger block, and a span holds fewer of them.
/// A thread's free blocks of one class.
/// Gives back a thread's blocks when it ends.
/// How many blocks a thread may keep after it has given a batch back.
/// How many blocks a thread takes or gives back at once.
/// The sizes go up by 16 to 128, and then by four steps to each doubling.
/// The spans of one class that have a block to give.
/// The start of the span of this size around a block, and its record.
/// The unused memory for spans of one size.
const CHUNK: usize = 1 << 26;
const CLASSES: usize = class_of_size(LARGEST) + 1;
const DONT_NEED: i32 = 4;
const fn class_of_size(size: usize) -> usize {
const fn pool_of(span_size: usize) -> usize {
const fn size_of_class(class: usize) -> usize {
const fn span_size(block_size: usize) -> usize {
const KEPT_UP_TO: usize = 1 << 15;
const LARGEST: usize = 1 << 20;
const POOLED: usize = 1 << 23;
const PRIVATE_ANONYMOUS: i32 = 0x22;
const READ_WRITE: i32 = 3;
const SMALLEST_SPAN: usize = 1 << 16;
const SPAN_SIZES: usize = pool_of(span_size(LARGEST)) + 1;
fn batch(class: usize) -> usize {
fn capacity(block_size: usize) -> usize {
fn class_of(layout: Layout) -> Option<usize> {
fn is_ending() -> bool {
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
fn refill(class: usize) -> *mut u8 {
fn room_after_giving(class: usize) -> usize {
fn span_around(block: *mut u8, size: usize) -> (*mut u8, *mut Span) {
fn spill(class: usize) {
impl Drop for Keeper {
impl Open {
impl Pool {
mod tests;
pub struct Allocator;
static OPEN: [Mutex<Open>; CLASSES] = [const { Mutex::new(Open(null_mut())) }; CLASSES];
static POOLS: [Mutex<Pool>; SPAN_SIZES] =
struct Block {
struct Keeper;
struct Kept {
struct Open(*mut Span);
struct Pool {
struct Span {
thread_local! {
thread_local!(static KEEPER: Keeper = const { Keeper });
unsafe extern "C" {
unsafe impl GlobalAlloc for Allocator {
unsafe impl Send for Open {}
unsafe impl Send for Pool {}
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr::{self, null_mut};
use std::sync::{Mutex, MutexGuard, PoisonError};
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
}
}
}
