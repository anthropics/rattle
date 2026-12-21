// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures: a node with the values of its free variables, and the frames that they are entered into.

use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{self, DEEP, FUZZY, Levels, Node, Tm};
use crate::value::*;
use std::cell::Cell;

/// The set bits of a mask, the lowest first.
#[derive(Clone)]
pub struct Bits(pub u64);

impl Iterator for Bits {
    type Item = u32;
    #[inline(always)]
    fn next(&mut self) -> Option<u32> {
        let it = (self.0 != 0).then(|| self.0.trailing_zeros())?;
        self.0 &= self.0 - 1;
        Some(it)
    }
}

/// The bits of a word, counted from `at`; then those of the next words, or the numbers of a list, each less `by`.
#[derive(Clone)]
pub(crate) struct Free<'h> {
    bits: Bits,
    at: u32,
    words: Run<'h>,
    far: &'h [u32],
    by: u32,
}

impl Iterator for Free<'_> {
    type Item = u32;
    #[inline(always)]
    fn next(&mut self) -> Option<u32> {
        loop {
            if let Some(bit) = self.bits.next() {
                return Some(self.at.wrapping_add(bit));
            }
            let Some(word) = self.words.0.split_off_first() else {
                return Some(self.far.split_off_first()? - self.by);
            };
            (self.bits, self.at) = (Bits(word.get()), self.at.wrapping_add(64));
        }
    }
}

/// An argument up to this size is evaluated when it is met, if that unfolds and computes nothing.
pub(crate) const LIGHT: u8 = 24;

impl<'h> Machine<'h> {
    /// The free variables of `t`. `under`: but for the innermost.
    #[inline(always)]
    pub(crate) fn free(&mut self, t: Tm, under: bool) -> Free<'h> {
        let (mask, by) = (self.terms.mask(t), u32::from(under));
        let (bits, at, words) = (Bits((mask & (DEEP - 1)) >> by), 0, Run::EMPTY);
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
            return Free {
                bits,
                at,
                words,
                far: &[],
                by,
            };
        }
        match self.terms.far(t) {
            Some(far) => Free {
                bits,
                at,
                words,
                far,
                by,
            },
            None => {
                let all = self.marked(t);
                self.meter.tick(u64::from(self.terms.loose(t)) / 16);
                let (bits, at) = (Bits(all.get(0).0 & !u64::from(by)), by.wrapping_neg());
                Free {
                    bits,
                    at,
                    words: all.from(1),
                    far: &[],
                    by,
                }
            }
        }
    }

    /// How many of them are less than x.
    pub(crate) fn place(&mut self, t: Tm, x: u32) -> u32 {
        let below = |word: u64, x: u32| (word & !u64::MAX.unbounded_shl(x)).count_ones();
        let low = below(self.terms.mask(t) & (DEEP - 1), x);
        match self.terms.flags(t) & FUZZY {
            0 if x < 64 => low,
            0 => {
                low + self
                    .terms
                    .far(t)
                    .expect("listed")
                    .partition_point(|&y| y < x) as u32
            }
            _ => {
                self.meter.tick(u64::from(x) / 512);
                let words = self.marked(t).to(x as usize / 64 + 1).iter();
                (0..)
                    .zip(words)
                    .map(|(k, word)| below(word.0, x - 64 * k))
                    .sum()
            }
        }
    }

    /// Those of a `FUZZY` text, a bit each; made once a task. Its parts get theirs first, while that takes little room.
    #[cold]
    fn marked(&mut self, t: Tm) -> Run<'h> {
        let mut below = vec![(t, false)];
        while let Some((u, ready)) = below.pop() {
            self.tick();
            if self.terms.flags(u) & FUZZY == 0 || self.wide.contains_key(&u) {
                continue;
            }
            if self.marks > (1 << 20) + self.meter.spent() {
                return self.gathered(t);
            }
            if ready {
                self.gathered(u);
            } else {
                below.push((u, true));
                below.extend(self.terms.kids(u).map(|(c, _)| (c, false)));
            }
        }
        self.wide[&t]
    }

    /// By a walk down to the parts whose variables are known.
    fn gathered(&mut self, t: Tm) -> Run<'h> {
        self.meter.probe();
        let all = self.zeros(self.terms.loose(t).div_ceil(64) as usize);
        let add = |k: usize, bits: u64| all.0[k].set(all.0[k].get() | bits);
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        while let Some((u, under)) = work.pop() {
            self.tick();
            if self.terms.loose(u) <= under || !seen.insert((u, under)) {
                continue;
            }
            if let Some(&part) = self.wide.get(&u) {
                let (part, by) = (part.from(under as usize / 64), under % 64);
                let word = |k: usize| part.0.get(k).map_or(0, Cell::get);
                let moved = |k| word(k) >> by | word(k + 1) << 1 << (63 - by);
                (0..part.len().min(all.len())).for_each(|k| add(k, moved(k)));
                self.meter.tick(part.len() as u64 / 8);
            } else if self.terms.flags(u) & FUZZY == 0 {
                let free = self.free(u, false).filter_map(|x| x.checked_sub(under));
                let count = free.map(|x| add(x as usize / 64, 1 << (x % 64))).count();
                self.meter.tick(count as u64 / 8);
            } else {
                work.extend(self.terms.kids(u).map(|(c, k)| (c, under + k)));
            }
        }
        self.marks += all.len() as u64;
        self.wide.insert(t, all);
