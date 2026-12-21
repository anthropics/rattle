// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of small numbers: places of a telescope, level parameters, variables. The first 64 lie in a word, the others on the heap.

use crate::close::Bits;
use crate::machine::Machine;
use crate::term::{FUZZY, Tm};

#[derive(Default, PartialEq, Eq, Hash, Debug)]
pub struct BitSet {
    low: u64,
    high: Option<Box<High>>,
}

/// The words behind the first. The last is not zero, so that equal sets are alike.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct High(Vec<u64>);

impl Clone for BitSet {
    #[inline(always)]
    fn clone(&self) -> BitSet {
        self.down(0)
    }
}

/// The numbers of a set, the least first.
pub struct Each<'a>(Bits, usize, &'a [u64]);

impl Iterator for Each<'_> {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        loop {
            if let Some(x) = self.0.next() {
                return Some(self.1 + x as usize);
            }
            (self.0, self.1) = (Bits(*self.2.split_off_first()?), self.1 + 64);
        }
    }
}

impl BitSet {
    pub const NONE: BitSet = BitSet::word(0);

    #[inline(always)]
    pub const fn word(low: u64) -> BitSet {
        BitSet { low, high: None }
    }

    /// The numbers below `n`.
    #[inline(always)]
    pub fn first(n: usize) -> BitSet {
        match n {
            ..=64 => BitSet::word(!u64::MAX.unbounded_shl(n as u32)),
            _ => BitSet::first_of_many(n),
        }
    }

    #[cold]
    fn first_of_many(n: usize) -> BitSet {
        let ones = |k: usize| !u64::MAX.unbounded_shl((n - 64 * k).min(64) as u32);
        BitSet::of_words((0..n.div_ceil(64)).map(ones))
    }

    #[cold]
    fn of_words(mut words: impl Iterator<Item = u64>) -> BitSet {
        let (low, mut high) = (words.next().unwrap_or(0), Vec::from_iter(words));
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        let high = (!high.is_empty()).then(|| Box::new(High(high)));
        BitSet { low, high }
    }

    #[inline(always)]
    fn high(&self) -> &[u64] {
        self.high.as_ref().map_or(&[], |it| &it.0)
    }

    fn word_at(&self, k: usize) -> u64 {
        match k.checked_sub(1) {
            None => self.low,
            Some(k) => self.high().get(k).copied().unwrap_or(0),
        }
    }

    /// How many words it takes.
    #[inline(always)]
    pub fn words(&self) -> usize {
        1 + self.high().len()
    }

    /// The one word that holds it all, if one does.
    #[inline(always)]
    pub fn as_word(&self) -> Option<u64> {
        self.high.is_none().then_some(self.low)
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.low == 0 && self.high.is_none()
    }

    #[inline(always)]
    pub fn has(&self, k: usize) -> bool {
        let word = if k < 64 {
            self.low
        } else {
            self.word_at(k / 64)
        };
        word >> (k % 64) & 1 == 1
    }

    #[inline(always)]
    pub fn add(&mut self, k: usize) {
        match k {
            ..64 => self.low |= 1 << k,
            _ => self.put_high(k, true),
        }
    }

    #[inline(always)]
    pub fn remove(&mut self, k: usize) {
        match k {
            ..64 => self.low &= !(1 << k),
            _ => self.put_high(k, false),
        }
    }

    #[cold]
    fn put_high(&mut self, k: usize, on: bool) {
        if self.has(k) == on {
            return;
        }
        let high = &mut self
            .high
            .get_or_insert_with(|| Box::new(High(Vec::new())))
            .0;
        high.resize(high.len().max(k / 64), 0);
        high[k / 64 - 1] ^= 1 << (k % 64);
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        self.high.take_if(|it| it.0.is_empty());
    }

    #[inline(always)]
    fn with(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
        match self.high.is_none() && other.high.is_none() {
            true => BitSet::word(op(self.low, other.low)),
            false => self.with_all(other, op),
        }
    }

    #[cold]
    fn with_all(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
        let words = self.words().max(other.words());
        BitSet::of_words((0..words).map(|k| op(self.word_at(k), other.word_at(k))))
    }

    #[inline(always)]
    pub fn or(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a | b)
    }

    #[inline(always)]
    pub fn and(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a & b)
    }

    #[inline(always)]
    pub fn less(&self, other: &BitSet) -> BitSet {
        self.with(other, |a, b| a & !b)
    }

    #[inline(always)]
    pub fn meets(&self, other: &BitSet) -> bool {
        self.low & other.low != 0 || (self.high().iter().zip(other.high())).any(|(a, b)| a & b != 0)
    }

    /// Those from `n` on, each less `n`.
    #[inline(always)]
    pub fn down(&self, n: usize) -> BitSet {
        match self.high {
            None => BitSet::word(self.low.unbounded_shr(n.min(64) as u32)),
            _ => self.all_down(n),
        }
    }

    #[cold]
    fn all_down(&self, n: usize) -> BitSet {
        let (skip, by) = (n / 64, (n % 64) as u32);
        let word = |k| self.word_at(k) >> by | self.word_at(k + 1).unbounded_shl(64 - by);
        BitSet::of_words((skip..self.words()).map(word))
    }

    /// Each number plus `n`.
    #[inline(always)]
    pub fn up(&self, n: usize) -> BitSet {
        match self.high.is_none() && (self.low == 0 || self.low.leading_zeros() as usize >= n) {
            true => BitSet::word(self.low.unbounded_shl(n as u32)),
            false => self.all_up(n),
        }
    }

    #[cold]
    fn all_up(&self, n: usize) -> BitSet {
        let (skip, by) = (n / 64, (n % 64) as u32);
        let before = |k: usize| k.checked_sub(1).map_or(0, |k| self.word_at(k));
        let word = |k| self.word_at(k) << by | before(k).unbounded_shr(64 - by);
        BitSet::of_words(std::iter::repeat_n(0, skip).chain((0..=self.words()).map(word)))
