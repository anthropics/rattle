// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels: max(n, αᵢ + nᵢ …), kept with n ≥ every nᵢ and the parameters in order, so that equal levels have one id.
//! A small n, or max(n, α + k), is its own id: the top bit, one more than the parameter or 0, n and k.

use crate::limit::{Limit, limit};
use crate::term::{Builder, Level, Levels, Terms};

/// The largest level that a term may write.
pub const MAX_WRITTEN: u64 = 1 << 24;
/// Parameters from here on are blanks.
pub const FIRST_BLANK: u32 = 1 << 16;
/// A declaration has fewer parameters than this; those above are for patterns.
pub const MOST_PARAMETERS: u32 = FIRST_BLANK / 2;

/// What a blank that was given up names, so that no term with it passes a writer unseen.
pub const GONE: u32 = FIRST_BLANK - 2;

/// How many parameters are gathered for one level before they are joined.
const MOST_PAIRS: usize = 1 << 22;

fn plus(a: u64, b: u64) -> u64 {
    a.checked_add(b).unwrap_or_else(|| limit(Limit::Ids))
}

fn wide(low: u32, high: u32) -> u64 {
    u64::from(low) | u64::from(high) << 32
}

const AT_SIGHT: u32 = 1 << 31;
const BITS: u32 = 6;

impl Level {
    /// `k` is at most `n`, and 0 if there is no parameter.
    #[inline]
    fn at_sight(p: Option<u32>, n: u64, k: u64) -> Option<Level> {
        let p = p.map_or(0, |p| p.saturating_add(1));
        (n >> BITS == 0 && p < AT_SIGHT >> (2 * BITS))
            .then_some(Level(AT_SIGHT | (p << BITS | n as u32) << BITS | k as u32))
    }

    #[inline(always)]
    fn seen(self) -> Option<(Option<u32>, u64, u64)> {
        let it = self.0.checked_sub(AT_SIGHT)?;
        let [n, k] = [it >> BITS, it].map(|it| u64::from(it % (1 << BITS)));
        Some(((it >> (2 * BITS)).checked_sub(1), n, k))
    }

    /// The greater of this, raised, and another, if all three are small.
    #[inline]
    fn joined(self, by: u64, other: Level) -> Option<Level> {
        match (self.seen()?, other.seen()?) {
            ((None, n, _), (p, m, k)) => Level::at_sight(p, m.max(n + by), k),
            ((p, n, k), (None, m, _)) => Level::at_sight(p, m.max(n + by), k + by),
            ((p, n, k), (q, m, j)) if p == q => Level::at_sight(p, m.max(n + by), j.max(k + by)),
            _ => None,
        }
    }
}

impl Terms {
    /// The n of a level.
    #[inline]
    pub fn level_constant(&self, l: Level) -> u64 {
        match l.seen() {
            Some((_, n, _)) => n,
            None => wide(self.level_words(l)[0], self.level_words(l)[1]),
        }
    }

    /// Its parameters with their offsets.
    #[inline]
    pub fn level_pairs(&self, l: Level) -> impl Iterator<Item = (u32, u64)> {
        let (one, rows) = match l.seen() {
            Some((p, _, k)) => (p.map(|p| (p, k)), &[][..]),
            None => (None, self.level_words(l)[2..].as_chunks().0),
        };
        (one.into_iter()).chain(rows.iter().map(|&[p, low, high]| (p, wide(low, high))))
    }

    /// `a ⊔ b = b`.
    pub fn fits_in(&self, a: Level, b: Level) -> bool {
        let mut over = self.level_pairs(b);
        let below = |x: (u32, u64)| over.find(|y| y.0 == x.0).is_some_and(|y| x.1 <= y.1);
        self.level_constant(a) <= self.level_constant(b) && self.level_pairs(a).all(below)
    }

    /// Of α + k: the parameter and k.
    #[inline]
    pub fn atom(&self, l: Level) -> Option<(u32, u32)> {
        if let Some((p, n, k)) = l.seen() {
            return Some((p.filter(|_| n == k)?, k as u32));
        }
        match *self.level_words(l) {
            [n, 0, p, k, 0] if n == k => Some((p, k)),
            _ => None,
        }
    }

    #[inline]
    pub fn has_blank(&self, l: Level) -> bool {
        self.level_scope(l) > FIRST_BLANK
    }

    /// One more than the largest parameter that occurs.
    #[inline]
    pub fn level_scope(&self, l: Level) -> u32 {
        if let Some((p, ..)) = l.seen() {
            return p.map_or(0, |p| p + 1);
        }
        let rows = self.level_words(l)[2..].as_chunks::<3>().0;
        rows.last().map_or(0, |x| x[0] + 1)
    }
}

