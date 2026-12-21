// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! TRUSTED: nodes in memory. The proof's class `Raw` states what it assumes of this file:
//! a node reads back as it was made, and a link or a cell holds only what was put there.
//!
//! A word is tag (8 bits), flags (5), three bits of this file's own, and an address or a leaf's aux (48).
//! A node at address p is: p[0] link, p[1] aux, p[2] len (32) top (24) weight (8), p[3..] kids.
//! Before it lie, if OPEN: p[-1] mask, p[-2] loose (32) count (32), then the list in halves; if CELLS: p[-1] key, p[-2 - k] cell k.
//! That is a FULL node. Most lasting nodes are SHORT: their aux and top are 0, the mask stands in top's place and gives loose, and
//! they begin at the upper half of p[1], which is the link: the low 16 bits of its word, and how far ahead it lies in units of 4 bytes.

#[cfg(miri)]
mod miri;
#[cfg(test)]
mod tests;

use super::hint;
#[cfg(miri)]
use miri::{madvise, mmap, munmap};

const OPEN: u64 = 8 << 8;
const FULL: u64 = 1 << 13;
const TASK: u64 = 1 << 14;
/// Without FULL. A leaf has neither bit, and a FULL node with cells has both.
const SHORT: u64 = 1 << 15;
const NODE: u64 = FULL | SHORT;
const CELLS: u64 = FULL | SHORT;
/// How many bytes ahead a SHORT node's link can lie.
const REACH: usize = 1 << 18;

#[derive(Clone, Copy)]
pub struct T(u64);

/// What a heap unwinds with at its limit.
pub struct Full;

/// Addresses: base <= next <= end <= base + size, and base..base + size is mapped. Under `ulimit` it grows in place, up to `most` bytes.
pub struct Arena {
    base: usize,
    next: usize,
    end: usize,
    size: usize,
    /// the bytes that it may hold until the next `reset`, at most `most`
    limit: usize,
    most: usize,
    grows: bool,
    task: u64,
}

/// The cells of the nodes in from..to. None at or above `clean` has been written.
/// Another arena may lie where this one has not yet grown, but only a task's nodes have cells, and no task meets another's.
pub struct Cells {
    from: usize,
    to: usize,
    clean: usize,
}

#[cfg(not(miri))]
unsafe extern "C" {
    fn mmap(at: usize, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> usize;
    fn munmap(at: usize, len: usize) -> i32;
    fn madvise(at: usize, len: usize, advice: i32) -> i32;
}

/// Fresh memory at that address, or anywhere if it is 0. It replaces no mapping.
fn map(at: usize, len: usize) -> Option<usize> {
    // read and write; private, anonymous, not reserved
    // SAFETY: the address is a hint, so nothing that is mapped moves.
    let base = unsafe { mmap(at, len, 3, 0x4022, -1, 0) };
    if base != usize::MAX && (at != 0 && base != at || (base + len) >> 48 != 0) {
        // SAFETY: it was made just now.
        unsafe { munmap(base, len) };
        return None;
    }
    (base != usize::MAX).then_some(base)
}

/// Asks for large pages past the first 8 MiB.
fn large_pages(a: &Arena) {
    // SAFETY: the range is within the mapping, or empty, and this advice changes no byte.
    unsafe { madvise(a.base + (1 << 23), a.size.saturating_sub(1 << 23), 14) };
}

/// # Safety
/// No node of the arena may be read after `reset` or its drop.
pub unsafe fn reserve(lasting: bool, bytes: usize) -> (Arena, Cells) {
    let found = hint::places(bytes).find_map(|(at, size)| Some((map(at, size)?, size, at != 0)));
    let Some((base, size, grows)) = found else {
        hint::no_room()
    };
    let most = if grows { bytes } else { size };
    let arena = Arena {
        base,
        next: base,
        end: base + size,
        size,
        limit: most,
        most,
        grows,
        task: if lasting { 0 } else { TASK },
    };
    large_pages(&arena);
    (
        arena,
        Cells {
            from: base,
            to: base + most,
            clean: base,
        },
    )
}

/// Moves `end` to `next` or past it, or unwinds.
#[cold]
fn grow(a: &mut Arena, next: usize) {
    let need = next - a.base;
    if need > a.limit {
        full()
    }
    let size = (need + need / 4).next_multiple_of(1 << 21).min(a.most);
    // (the tables that go with the nodes have to fit too)
    hint::want_room(size - a.size + if a.task == 0 { size / 4 } else { size });
    map(a.base + a.size, size - a.size).unwrap_or_else(|| hint::no_room());
    (a.size, a.end) = (size, a.base + size.min(a.limit));
    large_pages(a);
}

pub fn make_room(a: &mut Arena, bytes: usize) {
    if a.next + bytes > a.end {
        grow(a, a.next + bytes)
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        // SAFETY: the mapping is this arena's, and `reserve`'s caller reads no node of it from now on.
        unsafe { munmap(self.base, self.size) };
    }
}

pub fn reset(a: &mut Arena, c: &mut Cells, bytes: usize) {
    const KEPT: usize = 1 << 24;
    assert!(c.to == a.base + a.most);
    #[cfg(miri)]
    miri::move_away(a, c);
    // SAFETY: the range is within the mapping, and `reserve`'s caller reads no node in it from now on.
    if a.grows && a.size > KEPT && unsafe { munmap(a.base + KEPT, a.size - KEPT) } == 0 {
        a.size = KEPT;
    } else if used(a) > KEPT {
        // SAFETY: the same.
        unsafe { madvise(a.base + KEPT, used(a) - KEPT, 4) };
    }
    a.limit = bytes.min(a.most);
    (a.next, a.end, c.from, c.clean) = (a.base, a.base + bytes.min(a.size), a.base, a.base);
}

#[inline(always)]
pub fn used(a: &Arena) -> usize {
    a.next.wrapping_sub(a.base)
}

// The callers of these four have seen by the word's bits that the node has a word k.
#[inline(always)]
fn read(t: T, k: isize) -> u64 {
    // SAFETY: see above; its arena stands, by the contract of `reserve`.
    unsafe { ((t.0 >> 16) as *const u64).offset(k).read_unaligned() }
}

#[inline(always)]
fn write(t: T, k: isize, w: u64) {
    // SAFETY: as for `read`; the caller holds the arena or its cells by `&mut`.
    unsafe { ((t.0 >> 16) as *mut u64).offset(k).write_unaligned(w) }
}

/// The same in halves of words.
#[inline(always)]
fn read_half(t: T, k: isize) -> u64 {
    // SAFETY: as for `read`; the address of a node is a multiple of 4.
    unsafe { *((t.0 >> 16) as *const u32).offset(k) as u64 }
}

#[inline(always)]
fn write_half(t: T, k: isize, w: u64) {
    assert!(w >> 32 == 0);
    // SAFETY: as for `write` and `read_half`.
    unsafe { *((t.0 >> 16) as *mut u32).offset(k) = w as u32 }
}

#[inline(always)]
fn is_short(t: T) -> bool {
    t.0 & NODE == SHORT
}

#[inline(always)]
fn read_if(t: T, bits: u64, k: isize) -> u64 {
    if t.0 & bits == bits { read(t, k) } else { 0 }
}

#[inline(always)]
pub fn word(t: T) -> u64 {
    t.0
}

#[inline(always)]
pub fn same(a: T, b: T) -> bool {
    a.0 == b.0
}

#[inline(always)]
pub fn lasting(t: T) -> bool {
    (t.0 & NODE != 0) & (t.0 & TASK == 0)
}

#[inline(always)]
pub fn tag(t: T) -> u8 {
    t.0 as u8
}

#[inline(always)]
pub fn flags(t: T) -> u8 {
    (t.0 >> 8) as u8 & 31
}

#[inline(always)]
pub fn aux(t: T) -> u64 {
    if t.0 & FULL != 0 {
        read(t, 1)
    } else if t.0 & SHORT != 0 {
        0
    } else {
        t.0 >> 16
    }
}

#[inline(always)]
pub fn len(t: T) -> usize {
    if t.0 & NODE == 0 {
        0
    } else {
        read(t, 2) as u32 as usize
    }
}

#[inline(always)]
pub fn top(t: T) -> u64 {
    if t.0 & NODE == 0 {
        0
    } else {
