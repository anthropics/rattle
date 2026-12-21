// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels: max(n, αᵢ + nᵢ …), kept with n ≥ every nᵢ and the parameters in order, so that equal levels have one id.

use crate::limit::{Limit, limit};
use crate::term::{Builder, Level, Levels, Terms};

/// The largest level that a term may write.
pub const MAX_WRITTEN: u64 = 1 << 24;
/// How many parameters are gathered for one level before they are joined.
const MOST_PAIRS: usize = 1 << 22;

fn plus(a: u64, b: u64) -> u64 {
    a.checked_add(b).unwrap_or_else(|| limit(Limit::Ids))
}

fn wide(low: u32, high: u32) -> u64 {
    u64::from(low) | u64::from(high) << 32
}

impl Terms {
    /// The n of a level.
    pub fn level_constant(&self, l: Level) -> u64 {
        wide(self.level_words(l)[0], self.level_words(l)[1])
    }

    /// Its parameters with their offsets.
    fn level_pairs(&self, l: Level) -> impl Iterator<Item = (u32, u64)> {
        let rows = self.level_words(l)[2..].as_chunks().0;
        rows.iter().map(|&[p, low, high]| (p, wide(low, high)))
    }

    /// `a ⊔ b = b`.
    pub fn fits_in(&self, a: Level, b: Level) -> bool {
        let mut over = self.level_pairs(b);
        let below = |x: (u32, u64)| over.find(|y| y.0 == x.0).is_some_and(|y| x.1 <= y.1);
        self.level_constant(a) <= self.level_constant(b) && self.level_pairs(a).all(below)
    }

    /// One more than the largest parameter that occurs.
    pub fn level_scope(&self, l: Level) -> u32 {
        let rows = self.level_words(l)[2..].as_chunks::<3>().0;
        rows.last().map_or(0, |x| x[0] + 1)
    }
}

impl Builder<'_> {
    pub fn level_nat(&mut self, n: u32) -> Level {
        Level(self.again([1, n, 0], |b| b.level(n.into(), Vec::new()).0))
    }

    pub fn level_param(&mut self, p: u32) -> Level {
        self.level(0, vec![(p, 0)])
    }

    /// max(n, αᵢ + nᵢ …) of pairs in any order.
    pub fn level(&mut self, n: u64, mut pairs: Vec<(u32, u64)>) -> Level {
        pairs.sort_by_key(|&(p, k)| (p, !k));
        pairs.dedup_by_key(|x| x.0);
        let n = pairs.iter().fold(n, |n, x| n.max(x.1));
        let mut words = vec![n as u32, (n >> 32) as u32];
        words.extend(
            pairs
