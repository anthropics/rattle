



























                .saturating_sub(number("/proc/self/status", taken)? << 10),
                want_room(128 * n);
            .find_map(|l| l.strip_prefix(name))?
            .lines()
            .next()?
            .ok()
            .ok()?
            .parse()
            .split_whitespace()
            // (the caller's vector is about to double, and a failed allocation would abort)
            1 << 45 | dice.hash_one(k) as usize >> 19 & usize::MAX << (37 - k / 16),
            celled: std::array::from_fn(|t| t < 128 && celled >> t & 1 == 1),
            FIRST,
            free.insert(n as u32);
            if n >= 1 << 16 && n.is_power_of_two() {
            number("/proc/self/limits", most)?
            return;
            vectors: Vec::new(),
            }
        &mut x.first
        &mut x.more[k - 1]
        (
        ("Max address space", "VmSize:"),
        ("Max data size", "VmData:"),
        )
        )
        .chain(sizes.map(|size| (0, size)))
        .fold(kind as u64, |h, &k| mix(h, raw::word(k))))
        .get(&((key >> 32) as u32).wrapping_add(skip as u32))
        .iter()
        .map(far)
        .map_or(0, |&n| n as usize)
        .wrapping_add(w.rotate_right(16))
        0 => &x.first,
        0 => last(kids, |k| raw::owns(a, k)),
        1
        >> (64 - super::NEAR.ilog2())) as usize
        _ => return 0,
        hash = hash.wrapping_add(1);
        if bytes > FIRST { room() } else { None },
        if let Entry::Vacant(free) = table.entry(hash) {
        k if k <= x.more.len() => &x.more[k - 1],
        mix(h, raw::word(k))
        no_room()
        RandomState::new(),
        return None;
        s.vectors.push(v)
        self.0
        self.0 = u64::from(hash) * 0x1_0000_0001
        sign => last(kids, |k| raw::word(k) & sign != 0),
        Some(
        Spare {
        std::fs::read_to_string(file)
        std::hint::select_unpredictable(own(k) & (raw::word(k) > raw::word(best)), k, best)
        sum.min(254) as u8 + 1
        table.reserve(ROOM);
        unreachable!()
        x.more.resize_with(k, Table::default);
        }
        }
    #[inline(always)]
    #[inline(always)]
    ((raw::word(a) ^ raw::word(cx) << 7).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    (0..left.map_or(0, |_| 128))
    (p as u64 ^ (p >> 64) as u64) & !0xffff_ffff
    );
    .filter_map(left)
    .into_iter()
    .min()
    // (128 GiB apart, and closer as the tries fail)
    // (the fraction of π)
    [
    ]
    celled: [bool; 256],
    const FIRST: usize = 1 << 21;
    end([c, b, cx, a]
    end(kids.iter().fold(aux.rotate_left(8) ^ tag as u64, |h, &k| {
    first: Table,
    fn finish(&self) -> u64 {
    fn write(&mut self, _: &[u8]) {
    fn write_u32(&mut self, hash: u32) {
    h.wrapping_mul(0x9E37_79B9_7F4A_7C15)
    if cfg!(miri) {
    if k > x.more.len() {
    if matches!(tag, super::FVAR | super::CLO | super::WCLO) {
    if room().is_some_and(|left| left < bytes) {
    if s.vectors.len() < 1 << 12 {
    if table.capacity() == 0 {
    kids.iter().fold(raw::leaf(0, 0, 0), |best, &k| {
    let (left, dice) = (
    let far = move |k: usize| {
    let k = key as u32 as usize;
    let left = |(most, taken)| {
    let mut hash = (key >> 32) as u32;
    let mut v = s.vectors.pop().unwrap_or_else(|| Vec::with_capacity(2));
    let number = |file: &str, name: &str| -> Option<usize> {
    let p = (h as u128).wrapping_mul(0x243F_6A88_85A3_08D3);
    let sizes = std::iter::successors(Some(whole), |&size| (size >= 1 << 22).then_some(size / 4));
    let table = if k == 0 {
    let table = match key as u32 as usize {
    let whole = left.map_or(bytes, |left| bytes.min(left / 16));
    loop {
    match raw::sign(a) {
    more: Vec<Table>,
    pub fn new(celled: u128) -> Spare {
    s.celled[tag as usize]
    std::panic::resume_unwind(Box::new(NoRoom))
    table
    v
    v.clear();
    vectors: Vec<Vec<T>>,
    x.first.clear();
    x.first.shrink_to(ROOM);
    x.more.clear();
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
    } else {
    } else {
    })
    })) | (age >> 20) as u64
    };
    };
    };
    };
    };
#[cold]
#[cold]
#[derive(Default)]
#[derive(Default)]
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Safe code of which the proof assumes nothing: whatever it answers is checked, or only costs time.
/// A hash in the high half, and in the low half the table: one for each stretch of the heap in which the youngest kid lies, so
/// A node's weight, from the sum of its kids'.
/// By hash. Where that is taken, by the next one that is free.
/// From keys to numbers above 0.
/// So many fit in a table as it is first made.
/// that the tables in use are small.
/// The bytes that `ulimit -v` and `ulimit -d` still allow, if either is set.
/// The number that was added under a like key, after `skip` others; else 0.
/// Under `ulimit` it begins small, far from other mappings.
/// What the store unwinds with when the process is out of address space.
/// Where to map a heap of at most so many bytes (0: anywhere), and how much of it, the best first.
const ROOM: usize = 1792;
fn end(h: u64) -> u64 {
fn last(kids: &[T], own: impl Fn(T) -> bool) -> T {
fn mix(h: u64, w: u64) -> u64 {
fn room() -> Option<usize> {
impl Hasher for Twice {
impl Spare {
pub fn add(x: &mut Index, key: u64, n: usize) {
pub fn celled(s: &Spare, tag: u8) -> bool {
pub fn clear(x: &mut Index) {
pub fn find(x: &Index, key: u64, skip: usize) -> usize {
pub fn give(s: &mut Spare, v: Vec<T>) {
pub fn near_key(cx: T, a: T) -> usize {
pub fn no_room() -> ! {
pub fn node_key(age: usize, tag: u8, aux: u64, kids: &[T]) -> u64 {
pub fn places(bytes: usize) -> impl Iterator<Item = (usize, usize)> {
pub fn row_key(kind: u8, cx: T, a: T, b: T, c: T) -> u64 {
pub fn take(s: &mut Spare) -> Vec<T> {
pub fn want_room(bytes: usize) {
pub fn weight(tag: u8, sum: u64) -> u8 {
pub fn youngest(a: &Arena, kids: &[T]) -> T {
pub struct Index {
pub struct NoRoom;
pub struct Spare {
struct Twice(u64);
type Table = HashMap<u32, u32, BuildHasherDefault<Twice>>;
use std::collections::hash_map::{Entry, HashMap};
use std::hash::{BuildHasher, BuildHasherDefault, Hasher, RandomState};
use super::raw::{self, Arena, T};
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
