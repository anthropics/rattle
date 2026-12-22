





















                    asm!("", options(nostack, preserves_flags));
                    offset = offset.wrapping_add(size_of::<Block>());
                    store(to, offset, block);
                "rep stosb",
                in("al") value as u8,
                inout("rcx") len => _,
                inout("rdi") to => _,
                let (a, b) = (load::<u8>(left, at), load::<u8>(right, at));
                let at = offset.wrapping_add(found.trailing_zeros() as usize);
                let block = ((lanes, lanes), (lanes, lanes));
                let last = len.wrapping_sub(size_of::<Block>());
                let mut offset = 0usize;
                options(nostack, preserves_flags),
                return 0;
                return i32::from(a).wrapping_sub(i32::from(b));
                store(to, last, block);
                u16::from_be(load(from, 0)).into(),
                u16::from_be(load(from, len.wrapping_sub(2))).into(),
                u32::from_be(load(from, 0)).into(),
                u32::from_be(load(from, len.wrapping_sub(4))).into(),
                u64::from_be(load(from, 0)),
                u64::from_be(load(from, len.wrapping_sub(8))),
                while offset < last {
                }
            "rep movsb",
            ),
            ),
            ),
            ),
            0 => (0, 0),
            0 => {}
            0 => {}
            1 => (load::<u8>(from, 0).into(), 0),
            1 => copy_ends::<u8>(to, from, len),
            1 => fill_ends(to, word as u8, len),
            17..=32 => copy_ends::<__m128i>(to, from, len),
            17..=32 => fill_ends(to, lanes, len),
            2..4 => (
            2..4 => copy_ends::<u16>(to, from, len),
            2..4 => fill_ends(to, word as u16, len),
            33..=64 => copy_ends::<Pair>(to, from, len),
            33..=64 => fill_ends(to, (lanes, lanes), len),
            4..8 => (
            4..8 => copy_ends::<u32>(to, from, len),
            4..8 => fill_ends(to, word as u32, len),
            65..LONG => {
            8..=16 => copy_ends::<u64>(to, from, len),
            8..=16 => fill_ends(to, word, len),
            _ => (
            _ => asm!(
            _ => copy_ends::<Block>(to, from, len),
            asm!("", options(nostack, preserves_flags));
            asm!("", options(nostack, preserves_flags));
            copy_down(to, from, len);
            copy_long(to, from, len);
            copy_long(to, from, len);
            copy_short(to, from, len);
            copy_short(to, from, len);
            copy_up(to, from, len);
            copy_up(to, from, len);
            end = end.wrapping_sub(size_of::<Block>());
            if found != 0 {
            if offset == last {
            inout("rcx") len => _,
            inout("rdi") to => _,
            inout("rsi") from => _,
            let ((a, b), (c, d)) = (ends(left, len), ends(right, len));
            let (first, second) = if a != c { (a, c) } else { (b, d) };
            let found = differing(left, right, offset);
            offset = last.min(offset.wrapping_add(16));
            offset = offset.wrapping_add(size_of::<Block>());
            options(nostack, preserves_flags),
            return i32::from(first > second).wrapping_sub(i32::from(first < second));
            store(to, end, load::<Block>(from, end));
            store(to, offset, load::<Block>(from, offset));
            }
            }
            }
        !(_mm_movemask_epi8(equal) as u32) & 0xffff
        );
        asm!(
        if len <= 16 {
        if len <= 2 * size_of::<Block>() {
        if len <= 2 * size_of::<Block>() {
        let (head, tail) = (load::<T>(from, 0), load::<T>(from, last));
        let equal = _mm_cmpeq_epi8(load(left, offset), load(right, offset));
        let head = load::<Block>(from, 0);
        let lanes = _mm_set1_epi8(value as i8);
        let last = len.wrapping_sub(16);
        let last = len.wrapping_sub(size_of::<Block>());
        let last = len.wrapping_sub(size_of::<T>());
        let mut end = len;
        let mut offset = 0usize;
        let mut offset = 0usize;
        let tail = load::<Block>(from, last);
        loop {
        match len {
        match len {
        match len {
        store(to, 0, head);
        store(to, 0, head);
        store(to, 0, value);
        store(to, last, tail);
        store(to, last, tail);
        store(to, len.wrapping_sub(size_of::<T>()), value);
        while end > size_of::<Block>() {
        while offset < last {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if len < LONG {
        } else if len < LONG || from.addr().wrapping_sub(to.addr()) < len {
        } else if to.addr().wrapping_sub(from.addr()) < len {
        } else {
        } else {
    let word = u64::from(value as u8).wrapping_mul(0x0101_0101_0101_0101);
    to
    to
    to
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe {
    unsafe { from.add(offset).cast::<T>().read_unaligned() }
    unsafe { memcmp(left, right, len) }
    unsafe { to.add(offset).cast::<T>().write_unaligned(value) }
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
#![allow(suspicious_runtime_symbol_definitions)]
#[cfg(test)]
#[cfg_attr(not(test), unsafe(no_mangle))]
#[cfg_attr(not(test), unsafe(no_mangle))]
#[cfg_attr(not(test), unsafe(no_mangle))]
#[cfg_attr(not(test), unsafe(no_mangle))]
#[cfg_attr(not(test), unsafe(no_mangle))]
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
#[path = "memory/tests.rs"]
//
//
// Modified by Anthropic, 2026-12-14
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Their pointers are to bytes, where that lint expects `c_void`.
//!
//! antt's kernel calls them, so they are trusted.
//! Copies, fills and comparisons of memory. They replace musl's, which go by bytes or start slowly.
//! optimizer from turning it into a call of the function that it is in. Offsets stay within the length, so
//! Short lengths take two overlapping accesses, one from each end. An empty `asm!` in a loop keeps the
//! their arithmetic wraps and has no check.
/// A bit for each of the 16 bytes at this offset that differ.
/// For a length from one to two times `T`'s. It reads everything first, so the ranges may overlap.
/// For a length up to 16: the first and the last bytes, as numbers whose order is that of the bytes.
/// For a length up to two blocks. The ranges may overlap.
/// For more than a block, where the source doesn't start inside the target.
/// For more than a block, where the target doesn't start inside the source.
/// From this length on, the processor's own string instructions are the faster way.
//===-- Generic implementation of memory function building blocks ---------===//
//===----------------------------------------------------------------------===//
const LONG: usize = 2048;
mod tests;
pub unsafe extern "C" fn bcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
pub unsafe extern "C" fn memcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
pub unsafe extern "C" fn memcpy(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
pub unsafe extern "C" fn memmove(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
pub unsafe extern "C" fn memset(to: *mut u8, value: i32, len: usize) -> *mut u8 {
type Block = (Pair, Pair);
type Pair = (__m128i, __m128i);
unsafe fn copy_down(to: *mut u8, from: *const u8, len: usize) {
unsafe fn copy_ends<T>(to: *mut u8, from: *const u8, len: usize) {
unsafe fn copy_long(to: *mut u8, from: *const u8, len: usize) {
unsafe fn copy_short(to: *mut u8, from: *const u8, len: usize) {
unsafe fn copy_up(to: *mut u8, from: *const u8, len: usize) {
unsafe fn differing(left: *const u8, right: *const u8, offset: usize) -> u32 {
unsafe fn ends(from: *const u8, len: usize) -> (u64, u64) {
unsafe fn fill_ends<T: Copy>(to: *mut u8, value: T, len: usize) {
unsafe fn load<T>(from: *const u8, offset: usize) -> T {
unsafe fn store<T>(to: *mut u8, offset: usize, value: T) {
use std::arch::asm;
use std::arch::x86_64::__m128i;
use std::arch::x86_64::_mm_cmpeq_epi8;
use std::arch::x86_64::_mm_movemask_epi8;
use std::arch::x86_64::_mm_set1_epi8;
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
