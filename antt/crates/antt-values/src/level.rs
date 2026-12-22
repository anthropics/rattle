

























                        continue;
                        limit(Limit::Rows)
                        pairs.push((p, by));
                    && let Some(it) = arg.joined(k, Level(AT_SIGHT | (n as u32) << BITS)) =>
                    .chain(b.terms.level_pairs(y))
                    .collect(),
                    .level_pairs(x)
                    if pairs.len() > MOST_PAIRS {
                    let Some(&arg) = terms.levels(args).get(p as usize) else {
                    n = n.max(plus(terms.level_constant(arg), by));
                    pairs.extend(terms.level_pairs(arg).map(|(q, k)| (q, k + by)));
                    }
                    };
                .0
                b.level(n, pairs).0
                b.terms
                for (p, by) in terms.level_pairs(l) {
                if let Some(arg) = terms.levels(args).get(p as usize)
                it
                let (mut n, mut pairs) = (terms.level_constant(l), Vec::new());
                n,
                n.max(plus(self.terms.level_constant(l), by)),
                pairs.collect(),
                }
            ((None, n, _), (p, m, k)) => Level::at_sight(p, m.max(n + by), k),
            ((p, n, k), (None, m, _)) => Level::at_sight(p, m.max(n + by), k + by),
            ((p, n, k), (q, m, j)) if p == q => Level::at_sight(p, m.max(n + by), j.max(k + by)),
            )
            )
            .0
            .then_some(Level(AT_SIGHT | (p << BITS | n as u32) << BITS | k as u32))
            [(p, k)] => Level::at_sight(Some(p), n, k),
            [] => Level::at_sight(None, n, 0),
            [n, 0, p, k, 0] if n == k => Some((p, k)),
            _ => Level(self.again([4, l.0, args.0], |b| {
            _ => None,
            _ => None,
            _ => None,
            b.level(
            b.level(n, b.terms.level_pairs(l).map(|(p, k)| (p, k + 1)).collect())
            b.levels(&all).0
            b.levels(&all).0
            let all = Vec::from_iter((0..n).map(|p| b.level_param(p)));
            let all = Vec::from_iter(b.terms.levels(ls).iter().map(|&l| b.inst_level(l, args)));
            let n = b.terms.level_constant(x).max(b.terms.level_constant(y));
            let n = plus(b.terms.level_constant(l), 1);
            let pairs = self.terms.level_pairs(l).map(|(p, k)| (p, k + by));
            let rows = pairs.iter().map(|&(p, k)| [p, k as u32, (k >> 32) as u32]);
            let rows = Vec::from_iter(rows);
            limit(Limit::Ids)
            None => (None, self.level_words(l)[2..].as_chunks().0),
            None => wide(self.level_words(l)[0], self.level_words(l)[1]),
            return both;
            return next;
            return p.map_or(0, |p| p + 1);
            return Some((p.filter(|_| n == k)?, k as u32));
            self.level(
            self.level_node([n as u32, (n >> 32) as u32], rows.as_flattened())
            Some((_, n, _)) => n,
            Some((None | Some(FIRST_BLANK..), ..)) => l,
            Some((p, _, k)) => (p.map(|p| (p, k)), &[][..]),
            Some((Some(p), 0, _)) => terms.levels(args).get(p as usize).copied().unwrap_or(l),
            Some((Some(p), n, k))
            {
            }
            })),
        (n >> BITS == 0 && p < AT_SIGHT >> (2 * BITS))
        (one.into_iter()).chain(rows.iter().map(|&[p, low, high]| (p, wide(low, high))))
        if let Some((p, ..)) = l.seen() {
        if let Some((p, n, k)) = l.seen() {
        if let Some(both) = x.joined(0, y) {
        if let Some(next) = l.joined(1, Level(AT_SIGHT)) {
        if n >= MOST_PARAMETERS {
        least.and_then(|n| l.joined(by, n)).unwrap_or_else(|| {
        let (one, rows) = match l.seen() {
        let [n, k] = [it >> BITS, it].map(|it| u64::from(it % (1 << BITS)));
        let below = |x: (u32, u64)| over.find(|y| y.0 == x.0).is_some_and(|y| x.1 <= y.1);
        let it = self.0.checked_sub(AT_SIGHT)?;
        let least = Level::at_sight(None, n, 0);
        let mut over = self.level_pairs(b);
        let n = pairs.iter().fold(n, |n, x| n.max(x.1));
        let p = p.map_or(0, |p| p.saturating_add(1));
        let rows = self.level_words(l)[2..].as_chunks::<3>().0;
        let small = match pairs[..] {
        let terms = self.terms;
        Level(self.again([2, l.0, 0], |b| {
        Level(self.again([3, x.0, y.0], |b| {
        Level::at_sight(None, n.into(), 0).unwrap_or_else(|| self.level(n.into(), Vec::new()))
        Level::at_sight(Some(p), 0, 0).unwrap_or_else(|| self.level(0, vec![(p, 0)]))
        Levels(self.again([10, n, 0], |b| {
        Levels(self.again([5, ls.0, args.0], |b| {
        match (self.seen()?, other.seen()?) {
        match *self.level_words(l) {
        match l.seen() {
        match l.seen() {
        pairs.dedup_by_key(|x| x.0);
        pairs.sort_by_key(|&(p, k)| (p, !k));
        rows.last().map_or(0, |x| x[0] + 1)
        self.level_constant(a) <= self.level_constant(b) && self.level_pairs(a).all(below)
        self.level_scope(l) > FIRST_BLANK
        small.unwrap_or_else(|| {
        Some(((it >> (2 * BITS)).checked_sub(1), n, k))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        }))
        }))
        }))
        }))
        };
        };
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    /// `a ⊔ b = b`.
    /// `k` is at most `n`, and 0 if there is no parameter.
    /// `l + by`, and at least `n`.
    /// Its parameters with their offsets.
    /// max(n, αᵢ + nᵢ …) of pairs in any order.
    /// Of α + k: the parameter and k.
    /// One more than the largest parameter that occurs.
    /// The first `n` parameters, standing for themselves.
    /// The greater of this, raised, and another, if all three are small.
    /// The level with each parameter replaced by the argument at its place, if there is one.
    /// The n of a level.
    a.checked_add(b).unwrap_or_else(|| limit(Limit::Ids))
    fn at_sight(p: Option<u32>, n: u64, k: u64) -> Option<Level> {
    fn joined(self, by: u64, other: Level) -> Option<Level> {
    fn seen(self) -> Option<(Option<u32>, u64, u64)> {
    pub fn atom(&self, l: Level) -> Option<(u32, u32)> {
    pub fn fits_in(&self, a: Level, b: Level) -> bool {
    pub fn has_blank(&self, l: Level) -> bool {
    pub fn identity(&mut self, n: u32) -> Levels {
    pub fn inst_level(&mut self, l: Level, args: Levels) -> Level {
    pub fn inst_levels(&mut self, ls: Levels, args: Levels) -> Levels {
    pub fn level(&mut self, n: u64, mut pairs: Vec<(u32, u64)>) -> Level {
    pub fn level_constant(&self, l: Level) -> u64 {
    pub fn level_max(&mut self, x: Level, y: Level) -> Level {
    pub fn level_nat(&mut self, n: u32) -> Level {
    pub fn level_pairs(&self, l: Level) -> impl Iterator<Item = (u32, u64)> {
    pub fn level_param(&mut self, p: u32) -> Level {
    pub fn level_raised(&mut self, l: Level, by: u64, n: u64) -> Level {
    pub fn level_scope(&self, l: Level) -> u32 {
    pub fn level_succ(&mut self, l: Level) -> Level {
    u64::from(low) | u64::from(high) << 32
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A small n, or max(n, α + k), is its own id: the top bit, one more than the parameter or 0, n and k.
//! Universe levels: max(n, αᵢ + nᵢ …), kept with n ≥ every nᵢ and the parameters in order, so that equal levels have one id.
/// A declaration has fewer parameters than this; those above are for patterns.
/// How many parameters are gathered for one level before they are joined.
/// Parameters from here on are blanks.
/// The largest level that a term may write.
/// What a blank that was given up names, so that no term with it passes a writer unseen.
const AT_SIGHT: u32 = 1 << 31;
const BITS: u32 = 6;
const MOST_PAIRS: usize = 1 << 22;
fn plus(a: u64, b: u64) -> u64 {
fn wide(low: u32, high: u32) -> u64 {
impl Builder<'_> {
impl Level {
impl Terms {
pub const FIRST_BLANK: u32 = 1 << 16;
pub const GONE: u32 = FIRST_BLANK - 2;
pub const MAX_WRITTEN: u64 = 1 << 24;
pub const MOST_PARAMETERS: u32 = FIRST_BLANK / 2;
use crate::limit::{Limit, limit};
use crate::term::{Builder, Level, Levels, Terms};
}
}
}
}
}
