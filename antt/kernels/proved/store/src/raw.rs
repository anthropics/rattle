





















































            clean: base,
            from: base,
            to: base + most,
            write_half(t, 3, half)
        && (c.from..c.to).contains(&((t.0 >> 16) as usize))
        && (read(t, -1) == key.0 || read(t, -2) | read(t, -3) == 0)
        && (t.0 & FULL != 0 || read_half(t, 3) != 0 || used(a).wrapping_sub(at) < REACH - 512)
        ((t.0 >> 16) + 4 * (half >> 16)) << 16 | half & 0xffff
        (-3..0).for_each(|k| write(t, k, 0));
        (read(t, 2) >> 56) as u8
        .enumerate()
        .for_each(|(k, &x)| write_half(t, -5 - k as isize, x as u64));
        // SAFETY: it was made just now.
        // SAFETY: the mapping is this arena's, and `reserve`'s caller reads no node of it from now on.
        // SAFETY: the same.
        0
        0
        0
        0
        0
        1
        3 * cells as usize,
        a,
        a.size = KEPT;
        all |= k.0;
        arena,
        assert!(k.0 & TASK == 0, "a lasting node over a task's");
        at + 1
        aux,
        base,
        bits(mask(t))
        Cells {
        end: base + size,
        full()
        full()
        full()
        grow(a, a.next + 8 * (before + 3 + kids.len()))
        grow(a, a.next + bytes)
        grow(a, next)
        grows,
        hint::no_room()
        if same(short_link(t, half), to) {
        kids,
        let ahead = (to.0 >> 16).wrapping_sub(t.0 >> 16) / 4;
        let half = (ahead & 0xffff) << 16 | to.0 & 0xffff;
        limit: most,
        most,
        next: base,
        read(t, 1)
        read(t, 2) >> 32 & 0xff_ffff
        read(t, 2) as u32 as usize
        read_if(t, FULL | OPEN, -1)
        read_if(t, FULL | OPEN, -2) as u32 as usize
        return None;
        return short_node(a, label, 0, weight, kids);
        return short_node(a, label, mask, weight, kids);
        short_link(t, read_half(t, 3))
        size,
        std::hint::select_unpredictable(t.0 & FULL != 0, read(t, 2) >> 32 & 0xff_ffff, 0)
        T(0)
        T(label.0 | (CELLS * cells as u64)),
        T(read(t, 0))
        t.0 >> 16
        task: if lasting { 0 } else { TASK },
        top,
        unsafe { madvise(a.base + KEPT, used(a) - KEPT, 4) };
        unsafe { munmap(base, len) };
        unsafe { munmap(self.base, self.size) };
        weight,
        write(t, (i as isize).wrapping_add(3), k.0);
        write(t, 0, to.0)
        write(t, 3 + i as isize, k.0);
        }
        },
    #[cfg(miri)]
    (
    (a.next, a.end, c.from, c.clean) = (a.base, a.base + bytes.min(a.size), a.base, a.base);
    (a.size, a.end) = (size, a.base + size.min(a.limit));
    (base != usize::MAX).then_some(base)
    (read_if(t, FULL | OPEN, -2) >> 32) as usize
    (t.0 & NODE != 0) & (((t.0 >> 16) as usize).wrapping_sub(a.base) < a.size)
    (t.0 & NODE != 0) & (t.0 & TASK == 0)
    (t.0 >> 8) as u8 & 31
    )
    );
    // (the tables that go with the nodes have to fit too)
    // read and write; private, anonymous, not reserved
    // SAFETY: as for `read`; the address of a node is a multiple of 4.
    // SAFETY: as for `read`; the caller holds the arena or its cells by `&mut`.
    // SAFETY: as for `write` and `read_half`.
    // SAFETY: see above; its arena stands, by the contract of `reserve`.
    // SAFETY: the address is a hint, so nothing that is mapped moves.
    // SAFETY: the range is within the mapping, and `reserve`'s caller reads no node in it from now on.
    // SAFETY: the range is within the mapping, or empty, and this advice changes no byte.
    /// the bytes that it may hold until the next `reset`, at most `most`
    64 - mask.leading_zeros() as usize
    a.0 == b.0
    a.limit = bytes.min(a.most);
    a.next = at.wrapping_add(8 * (3 + kids.len()));
    a.next = next;
    a.next.wrapping_sub(a.base)
    a.task
    a: &mut Arena,
    a: &mut Arena,
    assert!(all & TASK <= a.task, "a lasting node over a task's");
    assert!(c.to == a.base + a.most);
    assert!(flags < 32 && aux >> 48 == 0);
    assert!(i < len(t));
    assert!(k < listed(t));
    assert!(kind < 2 && serves(c, key, t));
    assert!(kind < 2 && serves(c, key, t));
    assert!(label.0 & OPEN != 0 && loose >> 32 == 0);
    assert!(label.0 & OPEN == 0);
    assert!(w >> 32 == 0);
    aux: u64,
    aux: u64,
    base: usize,
    c.clean = c.clean.max((t.0 >> 16) as usize + 1);
    c.from = c.clean;
    cells: bool,
    clean: usize,
    const KEPT: usize = 1 << 24;
    end: usize,
    flags: u8,
    flags: u8,
    fn drop(&mut self) {
    fn madvise(at: usize, len: usize, advice: i32) -> i32;
    fn mmap(at: usize, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> usize;
    fn munmap(at: usize, len: usize) -> i32;
    for (i, k) in kids.iter().enumerate() {
    for (i, k) in kids.iter().enumerate() {
    from: usize,
    grows: bool,
    hint::want_room(size - a.size + if a.task == 0 { size / 4 } else { size });
    if (kids.len() | before) >> 32 != 0 || top >> 24 != 0 {
    if 8 * (before + 3 + kids.len()) > a.end.wrapping_sub(a.next) {
    if a.grows && a.size > KEPT && unsafe { munmap(a.base + KEPT, a.size - KEPT) } == 0 {
    if a.next + bytes > a.end {
    if a.task == 0 && aux | top == 0 {
    if a.task | aux | top | mask >> 24 == 0 && loose == bits(mask) && list.is_empty() {
    if age(a, t) == 0 {
    if base != usize::MAX && (at != 0 && base != at || (base + len) >> 48 != 0) {
    if cells {
    if is_short(t) {
    if is_short(t) {
    if kids.len() >> 32 != 0 {
    if need > a.limit {
    if next > a.end {
    if owns(a, t)
    if owns(a, t) && t.0 & FULL != 0 {
    if t.0 & bits == bits { read(t, k) } else { 0 }
    if t.0 & FULL != 0 {
    if t.0 & NODE == 0 {
    if t.0 & NODE == 0 {
    if t.0 & NODE == 0 {
    kids: &[T],
    kids: &[T],
    large_pages(&arena);
    large_pages(a);
    let (t, mut all) = (T((at as u64) << 16 | FULL | a.task | label.0), 0);
    let arena = Arena {
    let at = ((t.0 >> 16) as usize).wrapping_sub(a.base);
    let at = (a.next - 12).max(a.base);
    let at = a.next.wrapping_add(8 * before);
    let base = unsafe { mmap(at, len, 3, 0x4022, -1, 0) };
    let found = hint::places(bytes).find_map(|(at, size)| Some((map(at, size)?, size, at != 0)));
    let label = leaf(tag, flags, 0);
    let label = leaf(tag, flags, 0);
    let most = if grows { bytes } else { size };
    let need = next - a.base;
    let next = at + 8 * (3 + kids.len());
    let size = (need + need / 4).next_multiple_of(1 << 21).min(a.most);
    let Some((base, size, grows)) = found else {
    let t = node(
    let t = node(a, 2 + list.len().div_ceil(2), label, aux, top, weight, kids);
    let t = T((at as u64) << 16 | SHORT | label.0);
    limit: usize,
    list.iter()
    list: &Vec<usize>,
    loose: usize,
    map(a.base + a.size, size - a.size).unwrap_or_else(|| hint::no_room());
    mask: u64,
    miri::move_away(a, c);
    most: usize,
    next: usize,
    read_half(t, -5 - k as isize) as usize
    size: usize,
    std::panic::resume_unwind(Box::new(Full))
    t
    t
    t
    t
    T(aux << 16 | (flags as u64) << 8 | tag as u64)
    T(if half == 0 {
    T(read(t, -2 - kind as isize))
    T(read(t, 3 + i as isize))
    t.0
    t.0 & CELLS == CELLS
    t.0 & NODE == SHORT
    t.0 as u8
    tag: u8,
    tag: u8,
    task: u64,
    to: usize,
    top: u64,
    top: u64,
    unsafe { ((t.0 >> 16) as *const u64).offset(k).read_unaligned() }
    unsafe { ((t.0 >> 16) as *mut u64).offset(k).write_unaligned(w) }
    unsafe { *((t.0 >> 16) as *const u32).offset(k) as u64 }
    unsafe { *((t.0 >> 16) as *mut u32).offset(k) = w as u32 }
    unsafe { madvise(a.base + (1 << 23), a.size.saturating_sub(1 << 23), 14) };
    weight: u8,
    weight: u8,
    write(t, -1, key.0);
    write(t, -1, mask);
    write(t, -2 - kind as isize, v.0);
    write(t, -2, (list.len() << 32 | loose) as u64);
    write(t, 0, 0);
    write(t, 1, aux);
    write(t, 2, (weight as u64) << 56 | mask << 32 | kids.len() as u64);
    write(t, 2, (weight as u64) << 56 | top << 32 | kids.len() as u64);
    write_half(t, 3, 0);
    {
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
    } else if owns(a, t) {
    } else if t.0 & FULL != 0 {
    } else if t.0 & SHORT != 0 {
    } else if used(a) > KEPT {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    };
    };
#[cfg(miri)]
#[cfg(miri)]
#[cfg(not(miri))]
#[cfg(test)]
#[cold]
#[cold]
#[derive(Clone, Copy)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
) -> T {
) -> T {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The callers of these four have seen by the word's bits that the node has a word k.
//!
//! A node at address p is: p[0] link, p[1] aux, p[2] len (32) top (24) weight (8), p[3..] kids.
//! a node reads back as it was made, and a link or a cell holds only what was put there.
//! A word is tag (8 bits), flags (5), three bits of this file's own, and an address or a leaf's aux (48).
//! Before it lie, if OPEN: p[-1] mask, p[-2] loose (32) count (32), then the list in halves; if CELLS: p[-1] key, p[-2 - k] cell k.
//! That is a FULL node. Most lasting nodes are SHORT: their aux and top are 0, the mask stands in top's place and gives loose, and
//! they begin at the upper half of p[1], which is the link: the low 16 bits of its word, and how far ahead it lies in units of 4 bytes.
//! TRUSTED: nodes in memory. The proof's class `Raw` states what it assumes of this file:
/// # Safety
/// Addresses: base <= next <= end <= base + size, and base..base + size is mapped. Under `ulimit` it grows in place, up to `most` bytes.
/// Another arena may lie where this one has not yet grown, but only a task's nodes have cells, and no task meets another's.
/// Asks for large pages past the first 8 MiB.
/// Fresh memory at that address, or anywhere if it is 0. It replaces no mapping.
/// How many bytes ahead a SHORT node's link can lie.
/// Moves `end` to `next` or past it, or unwinds.
/// No node of the arena may be read after `reset` or its drop.
/// Of a node of this arena, one more than its offset in bytes; else 0. Also 0 once an empty link could not reach a new node.
/// The bit that the nodes of a task's arena have; of another arena 0.
/// The cells of the nodes in from..to. None at or above `clean` has been written.
/// The node has cells, which are empty or serve this key.
/// The same in halves of words.
/// What a heap unwinds with at its limit.
/// Without FULL. A leaf has neither bit, and a FULL node with cells has both.
const CELLS: u64 = FULL | SHORT;
const FULL: u64 = 1 << 13;
const NODE: u64 = FULL | SHORT;
const OPEN: u64 = 8 << 8;
const REACH: usize = 1 << 18;
const SHORT: u64 = 1 << 15;
const TASK: u64 = 1 << 14;
fn bits(mask: u64) -> usize {
fn full() -> ! {
fn grow(a: &mut Arena, next: usize) {
fn is_short(t: T) -> bool {
fn large_pages(a: &Arena) {
fn map(at: usize, len: usize) -> Option<usize> {
fn node(a: &mut Arena, before: usize, label: T, aux: u64, top: u64, weight: u8, kids: &[T]) -> T {
fn read(t: T, k: isize) -> u64 {
fn read_half(t: T, k: isize) -> u64 {
fn read_if(t: T, bits: u64, k: isize) -> u64 {
fn short_link(t: T, half: u64) -> T {
fn short_node(a: &mut Arena, label: T, mask: u64, weight: u8, kids: &[T]) -> T {
fn write(t: T, k: isize, w: u64) {
fn write_half(t: T, k: isize, w: u64) {
impl Drop for Arena {
mod miri;
mod tests;
pub fn age(a: &Arena, t: T) -> usize {
pub fn aux(t: T) -> u64 {
pub fn cell(c: &Cells, kind: u8, key: T, t: T) -> T {
pub fn closed_node(
pub fn flags(t: T) -> u8 {
pub fn forget(c: &mut Cells) {
pub fn kid(t: T, i: usize) -> T {
pub fn lasting(t: T) -> bool {
pub fn leaf(tag: u8, flags: u8, aux: u64) -> T {
pub fn len(t: T) -> usize {
pub fn link(a: &Arena, t: T) -> T {
pub fn listed(t: T) -> usize {
pub fn listed_at(t: T, k: usize) -> usize {
pub fn loose(t: T) -> usize {
pub fn make_room(a: &mut Arena, bytes: usize) {
pub fn mask(t: T) -> u64 {
pub fn open_node(
pub fn owns(a: &Arena, t: T) -> bool {
pub fn reset(a: &mut Arena, c: &mut Cells, bytes: usize) {
pub fn same(a: T, b: T) -> bool {
pub fn serves(c: &Cells, key: T, t: T) -> bool {
pub fn set_cell(c: &mut Cells, kind: u8, key: T, t: T, v: T) {
pub fn set_link(a: &mut Arena, t: T, to: T) {
pub fn sign(a: &Arena) -> u64 {
pub fn tag(t: T) -> u8 {
pub fn top(t: T) -> u64 {
pub fn used(a: &Arena) -> usize {
pub fn weight(t: T) -> u8 {
pub fn word(t: T) -> u64 {
pub struct Arena {
pub struct Cells {
pub struct Full;
pub struct T(u64);
pub unsafe fn reserve(lasting: bool, bytes: usize) -> (Arena, Cells) {
unsafe extern "C" {
use miri::{madvise, mmap, munmap};
use super::hint;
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
}
}
