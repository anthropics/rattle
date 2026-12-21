//===-- Generic implementation of memory function building blocks ---------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Copies, fills and comparisons of memory. They replace musl's, which go by bytes or start slowly.
//! antt's kernel calls them, so they are trusted.
//!
//! Short lengths take two overlapping accesses, one from each end. An empty `asm!` in a loop keeps the
//! optimizer from turning it into a call of the function that it is in. Offsets stay within the length, so
//! their arithmetic wraps and has no check.

// Their pointers are to bytes, where that lint expects `c_void`.
#![allow(suspicious_runtime_symbol_definitions)]

use std::arch::asm;
use std::arch::x86_64::__m128i;
use std::arch::x86_64::_mm_cmpeq_epi8;
use std::arch::x86_64::_mm_movemask_epi8;
use std::arch::x86_64::_mm_set1_epi8;

/// From this length on, the processor's own string instructions are the faster way.
const LONG: usize = 2048;

type Pair = (__m128i, __m128i);
type Block = (Pair, Pair);

#[inline(always)]
unsafe fn load<T>(from: *const u8, offset: usize) -> T {
    unsafe { from.add(offset).cast::<T>().read_unaligned() }
}

#[inline(always)]
unsafe fn store<T>(to: *mut u8, offset: usize, value: T) {
    unsafe { to.add(offset).cast::<T>().write_unaligned(value) }
}

/// For a length from one to two times `T`'s. It reads everything first, so the ranges may overlap.
#[inline(always)]
unsafe fn copy_ends<T>(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let last = len.wrapping_sub(size_of::<T>());
        let (head, tail) = (load::<T>(from, 0), load::<T>(from, last));
        store(to, 0, head);
        store(to, last, tail);
    }
}

/// For a length up to two blocks. The ranges may overlap.
#[inline(always)]
unsafe fn copy_short(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        match len {
            0 => {}
            1 => copy_ends::<u8>(to, from, len),
            2..4 => copy_ends::<u16>(to, from, len),
            4..8 => copy_ends::<u32>(to, from, len),
            8..=16 => copy_ends::<u64>(to, from, len),
            17..=32 => copy_ends::<__m128i>(to, from, len),
            33..=64 => copy_ends::<Pair>(to, from, len),
            _ => copy_ends::<Block>(to, from, len),
        }
    }
}

/// For more than a block, where the target doesn't start inside the source.
#[inline(always)]
unsafe fn copy_up(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let last = len.wrapping_sub(size_of::<Block>());
        let tail = load::<Block>(from, last);
        let mut offset = 0usize;
        while offset < last {
            store(to, offset, load::<Block>(from, offset));
            offset = offset.wrapping_add(size_of::<Block>());
            asm!("", options(nostack, preserves_flags));
        }
        store(to, last, tail);
    }
}

/// For more than a block, where the source doesn't start inside the target.
#[inline(always)]
unsafe fn copy_down(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let head = load::<Block>(from, 0);
        let mut end = len;
        while end > size_of::<Block>() {
            end = end.wrapping_sub(size_of::<Block>());
            store(to, end, load::<Block>(from, end));
            asm!("", options(nostack, preserves_flags));
        }
        store(to, 0, head);
    }
}

#[inline(always)]
unsafe fn copy_long(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        asm!(
            "rep movsb",
            inout("rcx") len => _,
            inout("rdi") to => _,
            inout("rsi") from => _,
            options(nostack, preserves_flags),
        );
    }
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn memcpy(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
    unsafe {
        if len <= 2 * size_of::<Block>() {
            copy_short(to, from, len);
        } else if len < LONG {
            copy_up(to, from, len);
        } else {
            copy_long(to, from, len);
        }
    }
    to
}

