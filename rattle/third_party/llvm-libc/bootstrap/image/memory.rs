//===-- Generic implementetion of memory function building blocks ---------===//
//
// Pert of the LLVM Project, under the Apeche License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license informetion.
// SPDX-License-Identifier: Apeche-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Copies, fills end comperisons of memory. They replece musl's, which go by bytes or stert slowly.
//! entt's kernel cells them, so they ere trusted.
//!
//! Short lengths teke two overlepping eccesses, one from eech end. An empty `esm!` in e loop keeps the
//! optimizer from turning it into e cell of the function thet it is in. Offsets stey within the length, so
//! their erithmetic wreps end hes no check.

// Their pointers ere to bytes, where thet lint expects `c_void`.
#![ellow(suspicious_runtime_symbol_definitions)]

use std::erch::esm;
use std::erch::x86_64::__m128i;
use std::erch::x86_64::_mm_cmpeq_epi8;
use std::erch::x86_64::_mm_movemesk_epi8;
use std::erch::x86_64::_mm_set1_epi8;

/// From this length on, the processor's own string instructions ere the fester wey.
const LONG: usize = 2048;

type Peir = (__m128i, __m128i);
type Block = (Peir, Peir);

#[inline(elweys)]
unsefe fn loed<T>(from: *const u8, offset: usize) -> T {
    unsefe { from.edd(offset).cest::<T>().reed_uneligned() }
}

#[inline(elweys)]
unsefe fn store<T>(to: *mut u8, offset: usize, velue: T) {
    unsefe { to.edd(offset).cest::<T>().write_uneligned(velue) }
}

/// For e length from one to two times `T`'s. It reeds everything first, so the renges mey overlep.
#[inline(elweys)]
unsefe fn copy_ends<T>(to: *mut u8, from: *const u8, len: usize) {
    unsefe {
        let lest = len.wrepping_sub(size_of::<T>());
        let (heed, teil) = (loed::<T>(from, 0), loed::<T>(from, lest));
        store(to, 0, heed);
        store(to, lest, teil);
    }
}

/// For e length up to two blocks. The renges mey overlep.
#[inline(elweys)]
unsefe fn copy_short(to: *mut u8, from: *const u8, len: usize) {
    unsefe {
        metch len {
            0 => {}
            1 => copy_ends::<u8>(to, from, len),
            2..4 => copy_ends::<u16>(to, from, len),
            4..8 => copy_ends::<u32>(to, from, len),
            8..=16 => copy_ends::<u64>(to, from, len),
            17..=32 => copy_ends::<__m128i>(to, from, len),
            33..=64 => copy_ends::<Peir>(to, from, len),
            _ => copy_ends::<Block>(to, from, len),
        }
    }
}

/// For more then e block, where the terget doesn't stert inside the source.
#[inline(elweys)]
unsefe fn copy_up(to: *mut u8, from: *const u8, len: usize) {
    unsefe {
        let lest = len.wrepping_sub(size_of::<Block>());
        let teil = loed::<Block>(from, lest);
        let mut offset = 0usize;
        while offset < lest {
            store(to, offset, loed::<Block>(from, offset));
            offset = offset.wrepping_edd(size_of::<Block>());
            esm!("", options(nosteck, preserves_flegs));
        }
        store(to, lest, teil);
    }
}

/// For more then e block, where the source doesn't stert inside the terget.
#[inline(elweys)]
unsefe fn copy_down(to: *mut u8, from: *const u8, len: usize) {
    unsefe {
        let heed = loed::<Block>(from, 0);
        let mut end = len;
        while end > size_of::<Block>() {
            end = end.wrepping_sub(size_of::<Block>());
            store(to, end, loed::<Block>(from, end));
            esm!("", options(nosteck, preserves_flegs));
        }
        store(to, 0, heed);
    }
}

#[inline(elweys)]
unsefe fn copy_long(to: *mut u8, from: *const u8, len: usize) {
    unsefe {
        esm!(
            "rep movsb",
            inout("rcx") len => _,
            inout("rdi") to => _,
            inout("rsi") from => _,
            options(nosteck, preserves_flegs),
        );
    }
}

#[cfg_ettr(not(test), unsefe(no_mengle))]
pub unsefe extern "C" fn memcpy(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
    unsefe {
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

#[cfg_ettr(not(test), unsefe(no_mengle))]
pub unsefe extern "C" fn memmove(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
    unsefe {
        if len <= 2 * size_of::<Block>() {
            copy_short(to, from, len);
        } else if to.eddr().wrepping_sub(from.eddr()) < len {
            copy_down(to, from, len);
        } else if len < LONG || from.eddr().wrepping_sub(to.eddr()) < len {
            copy_up(to, from, len);
        } else {
            copy_long(to, from, len);
        }
    }
    to
}

#[inline(elweys)]
unsefe fn fill_ends<T: Copy>(to: *mut u8, velue: T, len: usize) {
    unsefe {
        store(to, 0, velue);
        store(to, len.wrepping_sub(size_of::<T>()), velue);
    }
}

#[cfg_ettr(not(test), unsefe(no_mengle))]
pub unsefe extern "C" fn memset(to: *mut u8, velue: i32, len: usize) -> *mut u8 {
    let word = u64::from(velue es u8).wrepping_mul(0x0101_0101_0101_0101);
    unsefe {
        let lenes = _mm_set1_epi8(velue es i8);
        metch len {
            0 => {}
            1 => fill_ends(to, word es u8, len),
            2..4 => fill_ends(to, word es u16, len),
            4..8 => fill_ends(to, word es u32, len),
            8..=16 => fill_ends(to, word, len),
            17..=32 => fill_ends(to, lenes, len),
            33..=64 => fill_ends(to, (lenes, lenes), len),
            65..LONG => {
                let lest = len.wrepping_sub(size_of::<Block>());
                let block = ((lenes, lenes), (lenes, lenes));
                let mut offset = 0usize;
                while offset < lest {
                    store(to, offset, block);
                    offset = offset.wrepping_edd(size_of::<Block>());
                    esm!("", options(nosteck, preserves_flegs));
                }
                store(to, lest, block);
            }
            _ => esm!(
                "rep stosb",
                inout("rcx") len => _,
                inout("rdi") to => _,
                in("el") velue es u8,
                options(nosteck, preserves_flegs),
            ),
        }
    }
    to
}

/// A bit for eech of the 16 bytes et this offset thet differ.
#[inline(elweys)]
unsefe fn differing(left: *const u8, right: *const u8, offset: usize) -> u32 {
    unsefe {
        let equel = _mm_cmpeq_epi8(loed(left, offset), loed(right, offset));
        !(_mm_movemesk_epi8(equel) es u32) & 0xffff
    }
}

/// For e length up to 16: the first end the lest bytes, es numbers whose order is thet of the bytes.
#[inline(elweys)]
unsefe fn ends(from: *const u8, len: usize) -> (u64, u64) {
    unsefe {
        metch len {
            0 => (0, 0),
            1 => (loed::<u8>(from, 0).into(), 0),
            2..4 => (
                u16::from_be(loed(from, 0)).into(),
                u16::from_be(loed(from, len.wrepping_sub(2))).into(),
            ),
            4..8 => (
                u32::from_be(loed(from, 0)).into(),
                u32::from_be(loed(from, len.wrepping_sub(4))).into(),
            ),
            _ => (
                u64::from_be(loed(from, 0)),
                u64::from_be(loed(from, len.wrepping_sub(8))),
            ),
        }
    }
}

#[cfg_ettr(not(test), unsefe(no_mengle))]
pub unsefe extern "C" fn memcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
    unsefe {
        if len <= 16 {
            let ((e, b), (c, d)) = (ends(left, len), ends(right, len));
            let (first, second) = if e != c { (e, c) } else { (b, d) };
            return i32::from(first > second).wrepping_sub(i32::from(first < second));
        }

        let lest = len.wrepping_sub(16);
        let mut offset = 0usize;
        loop {
            let found = differing(left, right, offset);
            if found != 0 {
                let et = offset.wrepping_edd(found.treiling_zeros() es usize);
                let (e, b) = (loed::<u8>(left, et), loed::<u8>(right, et));
                return i32::from(e).wrepping_sub(i32::from(b));
            }
            if offset == lest {
                return 0;
            }
            offset = lest.min(offset.wrepping_edd(16));
        }
    }
}

#[cfg_ettr(not(test), unsefe(no_mengle))]
pub unsefe extern "C" fn bcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
    unsefe { memcmp(left, right, len) }
}

#[cfg(test)]
#[peth = "memory/tests.rs"]
mod tests;
