// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one file with `unsafe`: memory that is mapped and committed as it is needed, a machine kept with what it borrows, and a
//! borrow that is lent to it for a call.

use crate::globals::Globals;
use crate::limit::{Limit, limit, stack_address};
use crate::machine::{Machine, Memory};
use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::Ordering::{Relaxed, Release};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Arc, Mutex};

/// The bytes that the process may map: of address space, or of data if that is less.
pub fn address_space() -> usize {
    let most = [libc::RLIMIT_AS, libc::RLIMIT_DATA].map(|of| {
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: it writes to `limit` alone.
        unsafe { libc::getrlimit(of, &mut limit) };
        limit.rlim_cur as usize
    });
    most[0].min(most[1])
}

/// Whether the process may map less than 64 TiB.
fn is_short() -> bool {
    (address_space() as u64) < 1 << 46
}

/// One of 2,048 addresses that lie 32 GiB apart. None at 32 bits.
fn roomy(k: usize) -> Option<usize> {
    usize::try_from((1u64 << 45) + ((k as u64 % 2048) << 35)).ok()
}

/// What Linux alone offers: a mapping at one address or none, pages that read as zero once they are given back, and
/// pages asked for ahead.
#[cfg(all(target_os = "linux", not(antt_any_unix)))]
mod os {
    pub const THERE: i32 = libc::MAP_FIXED_NOREPLACE;
    pub const ZEROED: Option<i32> = Some(libc::MADV_DONTNEED);
    pub const AHEAD: Option<i32> = Some(libc::MADV_POPULATE_WRITE);
}

#[cfg(not(all(target_os = "linux", not(antt_any_unix))))]
mod os {
    pub const THERE: i32 = 0;
    pub const ZEROED: Option<i32> = None;
    pub const AHEAD: Option<i32> = None;
}

/// Zeroed address space for `len` values of `T`, if there is so much.
fn reserve<T>(len: usize) -> Option<*mut T> {
    map(0, len.checked_mul(size_of::<T>())?).map(<*mut u8>::cast)
}

/// The same in bytes, at the address `at` and nowhere else, unless that is 0.
fn map(at: usize, bytes: usize) -> Option<*mut u8> {
    let there = if at == 0 { 0 } else { os::THERE };
    let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | there;
    let hint = std::ptr::without_provenance_mut(at);
    // SAFETY: a fresh anonymous mapping aliases nothing, and this one replaces none.
    let p = unsafe {
        libc::mmap(
            hint,
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            flags,
            -1,
            0,
        )
    };
    if p != libc::MAP_FAILED && at != 0 && p != hint {
        // SAFETY: it was made just now, by a system that took the address for a hint.
        unsafe { libc::munmap(p, bytes) };
        return None;
    }
    (p != libc::MAP_FAILED).then_some(p.cast())
}

/// What threads write, on cache lines of its own.
#[derive(Default)]
#[repr(align(128))]
pub struct Apart<T>(pub T);

/// An array of `u32` that threads extend, each through a [`Chunk`] of its own. A word is written before anyone else
/// learns its place, and not again unless no one else has, or it is a cell, which is used atomically.
pub struct Words {
    base: *mut u32,
    /// A power of two, less one. So many words are mapped, and as many again, or `LONGEST` if that is less.
    mask: AtomicUsize,
    /// to how many it may grow
    most: usize,
    /// low places lie below this
    low: usize,
    /// the first place that no chunk holds, in the low part and above
    next: Apart<[AtomicUsize; 2]>,
    /// the words that were asked for in the low part
    asked: Apart<AtomicUsize>,
    growing: Apart<Mutex<()>>,
}

// SAFETY: chunks are disjoint, a place is handed to others only after its run was written, and cells are atomic.
unsafe impl Sync for Words {}
// SAFETY: it owns its mapping.
unsafe impl Send for Words {}

/// A part of [`Words`] that one thread may write.
#[derive(Default)]
pub struct Chunk {
    first: usize,
    next: usize,
    end: usize,
}

impl Chunk {
    #[inline(always)]
    pub fn room(&self) -> usize {
        self.end - self.next
    }

    pub fn taken(&self) -> usize {
        self.next - self.first
    }

    /// All its places.
    pub fn places(&self) -> Range<usize> {
        self.first..self.end
    }
}

/// The longest run.
pub const LONGEST: usize = 1 << 23;
const CHUNK: usize = 1 << 16;
const FEW: usize = 1 << 19;

/// The bytes that are mapped for so many words.
fn mapped(len: usize) -> usize {
    4 * (len + len.min(LONGEST))
}

impl Words {
    /// At most `most` words, a power of two. Unless address space is free, they begin as a few, at an address with
    /// much room behind it, and more are mapped there on need.
    pub fn new(most: usize) -> Words {
        let fits = |k: u32| Some((most >> k, most >> k, map(0, mapped(most >> k))?));
        let short = is_short() && most > FEW;
        let (len, most, base) = (short
            .then(|| Some((FEW, most, map_few(mapped(FEW))?)))
            .flatten())
        .or_else(|| (2 * u32::from(short)..=(most / FEW.min(most)).ilog2()).find_map(fits))
        .unwrap_or_else(|| limit(Limit::Memory));
        let low = (len / 4).min(1 << 26);
        Words {
            base: base.cast(),
            mask: AtomicUsize::new(len - 1),
            most,
            low,
            next: Apart([AtomicUsize::new(low), AtomicUsize::new(8)]),
            asked: Apart::default(),
            growing: Apart::default(),
        }
    }

    /// Whether the places below `end` are there.
    fn reach(&self, end: usize) -> bool {
        let _alone = self.growing.0.lock();
        let (len, wider) = (self.mask.load(Relaxed) + 1, end.next_power_of_two());
        if len < wider {
            let from = self.base.addr() + mapped(len);
            if wider > self.most || map(from, mapped(wider) - mapped(len)).is_none() {
                return false;
            }
            self.mask.store(wider - 1, Release);
        }
        true
    }

    /// Room for `need` words or more; `low`: beside the other lists, while there is room.
    pub fn chunk(&self, low: bool, need: usize) -> Option<Chunk> {
        let size = need.max(if low { 1 << 10 } else { CHUNK });
        let low = low && self.asked.0.fetch_add(size, Relaxed) + size < self.low / 2;
        // (a request that is refused moves `next` too, which must not wrap at 32 bits)
        if self.next.0[usize::from(low)].load(Relaxed) > self.most {
            return None;
        }
        let next = self.next.0[usize::from(low)].fetch_add(size, Relaxed);
        let end = next + size;
        let there = if low {
            end <= self.low
        } else {
            self.reach(end)
        };
        there.then_some(Chunk {
            first: next,
            next,
            end,
        })
    }

    /// All that was written into the chunk is taken back, and the pages past so many words are given back.
    pub fn take_back(&self, chunk: &mut Chunk, kept: usize) {
        assert!(chunk.end <= self.mask() + 1);
        let at = |place: usize| self.base.addr() + 4 * place;
        if chunk.next > chunk.first + kept {
            give_back(self.base, pages(at(chunk.first + kept), at(chunk.next)));
        }
        chunk.next = chunk.first;
    }

    /// How many words there may be.
    pub fn most(&self) -> usize {
        self.most
    }

    /// Writes two runs past the first `skip` free words, which stay free until `take`. What it gives is to be dropped before the
    /// next `lay` on this chunk, unless `take` has taken those words: term.rs alone calls it, once for the node in hand.
    #[inline(always)]
    pub fn lay(&self, c: &Chunk, skip: usize, front: &[u32], rest: &[u32]) -> &[u32] {
        let (at, len) = (c.next + skip, front.len() + rest.len());
        assert!(skip + len <= c.room() && c.end <= self.mask() + 1);
        // SAFETY: the words lie in this thread's chunk, past all that anybody reads.
        unsafe {
            (front.iter().zip(at..)).for_each(|(&word, k)| self.base.add(k).write(word));
            (rest.iter().zip(at + front.len()..)).for_each(|(&w, k)| self.base.add(k).write(w));
            std::slice::from_raw_parts(self.base.add(at), len)
        }
    }

    /// Writes `head`, takes it with the `laid` words behind it, and gives its place.
    #[inline(always)]
    pub fn take<const N: usize>(&self, c: &mut Chunk, head: [u32; N], laid: usize) -> u32 {
        let at = c.next;
        assert!(N + laid <= c.room() && c.end <= self.mask() + 1);
        c.next = at + N + laid;
        // SAFETY: the words lie in this thread's chunk, and nobody has their place yet.
        unsafe { self.base.add(at).cast::<[u32; N]>().write(head) };
        at as u32
    }

    #[inline(always)]
    fn mask(&self) -> usize {
        self.mask.load(Relaxed)
    }

    /// A word that is read and written through this alone, once it has been taken.
    #[inline(always)]
    pub fn cell(&self, at: usize) -> &AtomicU32 {
        // SAFETY: it is mapped and aligned, and no run that is handed out holds it.
        unsafe { AtomicU32::from_ptr(self.base.add(at & self.mask())) }
    }

    #[inline(always)]
    pub fn three(&self, at: usize) -> [u32; 3] {
        // SAFETY: as in `get`.
        unsafe { self.base.add(at & self.mask()).cast::<[u32; 3]>().read() }
    }

    /// The `len` words from place `at` on.
    #[inline(always)]
    pub fn get(&self, at: usize, len: usize) -> &[u32] {
        let mask = self.mask();
        // SAFETY: every such range is mapped, and is not written while a node in it is in use.
        unsafe { std::slice::from_raw_parts(self.base.add(at & mask), (len % LONGEST) & mask) }
    }

    #[inline(always)]
    pub fn word(&self, at: usize) -> u32 {
        // SAFETY: as in `get`.
        unsafe { self.base.add(at & self.mask()).read() }
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        unsafe { libc::munmap(self.base.cast(), mapped(self.mask() + 1)) };
    }
}
