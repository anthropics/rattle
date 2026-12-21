// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Safe code of which the proof assumes nothing: whatever it answers is checked, or only costs time.

use super::raw::{self, Arena, T};
use std::collections::hash_map::{Entry, HashMap};
use std::hash::{BuildHasher, BuildHasherDefault, Hasher, RandomState};

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    h.wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .wrapping_add(w.rotate_right(16))
}

#[inline(always)]
fn end(h: u64) -> u64 {
    // (the fraction of π)
    let p = (h as u128).wrapping_mul(0x243F_6A88_85A3_08D3);
    (p as u64 ^ (p >> 64) as u64) & !0xffff_ffff
}

/// A hash in the high half, and in the low half the table: one for each stretch of the heap in which the youngest kid lies, so
/// that the tables in use are small.
#[inline(always)]
pub fn node_key(age: usize, tag: u8, aux: u64, kids: &[T]) -> u64 {
    end(kids.iter().fold(aux.rotate_left(8) ^ tag as u64, |h, &k| {
        mix(h, raw::word(k))
    })) | (age >> 20) as u64
}

#[inline(always)]
pub fn row_key(kind: u8, cx: T, a: T, b: T, c: T) -> u64 {
    end([c, b, cx, a]
        .iter()
        .fold(kind as u64, |h, &k| mix(h, raw::word(k))))
}

#[inline(always)]
pub fn near_key(cx: T, a: T) -> usize {
    ((raw::word(a) ^ raw::word(cx) << 7).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        >> (64 - super::NEAR.ilog2())) as usize
}

#[inline(always)]
pub fn youngest(a: &Arena, kids: &[T]) -> T {
    match raw::sign(a) {
        0 => last(kids, |k| raw::owns(a, k)),
        sign => last(kids, |k| raw::word(k) & sign != 0),
    }
}

#[inline(always)]
fn last(kids: &[T], own: impl Fn(T) -> bool) -> T {
    kids.iter().fold(raw::leaf(0, 0, 0), |best, &k| {
        std::hint::select_unpredictable(own(k) & (raw::word(k) > raw::word(best)), k, best)
    })
}

/// From keys to numbers above 0.
#[derive(Default)]
pub struct Index {
    first: Table,
    more: Vec<Table>,
}

/// By hash. Where that is taken, by the next one that is free.
type Table = HashMap<u32, u32, BuildHasherDefault<Twice>>;

#[derive(Default)]
struct Twice(u64);

impl Hasher for Twice {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    #[inline(always)]
    fn write_u32(&mut self, hash: u32) {
        self.0 = u64::from(hash) * 0x1_0000_0001
    }
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// So many fit in a table as it is first made.
const ROOM: usize = 1792;

/// The number that was added under a like key, after `skip` others; else 0.
#[inline(always)]
pub fn find(x: &Index, key: u64, skip: usize) -> usize {
    let table = match key as u32 as usize {
        0 => &x.first,
        k if k <= x.more.len() => &x.more[k - 1],
        _ => return 0,
    };
    table
        .get(&((key >> 32) as u32).wrapping_add(skip as u32))
        .map_or(0, |&n| n as usize)
}

#[inline(always)]
pub fn add(x: &mut Index, key: u64, n: usize) {
    let k = key as u32 as usize;
    if k > x.more.len() {
        x.more.resize_with(k, Table::default);
    }
    let table = if k == 0 {
        &mut x.first
    } else {
        &mut x.more[k - 1]
    };
    if table.capacity() == 0 {
        table.reserve(ROOM);
    }
    let mut hash = (key >> 32) as u32;
    loop {
        if let Entry::Vacant(free) = table.entry(hash) {
            free.insert(n as u32);
            // (the caller's vector is about to double, and a failed allocation would abort)
            if n >= 1 << 16 && n.is_power_of_two() {
                want_room(128 * n);
