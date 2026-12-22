


















































                .and(&set.down(from));
                .down(under as usize)
                .variables_listed(t)
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                a.iter().filter_map(|k| k.checked_sub(n)).collect()
                return BitSet::word(named);
                return named != 0;
                return Some(self.1 + x as usize);
                x.down(n),
            (seed >> 33) as usize % n
            (self.0, self.1) = (Bits(*self.2.split_off_first()?), self.1 + 64);
            );
            ..64 => self.low &= !(1 << k),
            ..64 => self.low |= 1 << k,
            ..=64 => BitSet::word(!u64::MAX.unbounded_shl(n as u32)),
            ..=64 => BitSet::word(self.low.reverse_bits().unbounded_shr(64 - n as u32)),
            .0;
            .as_word()
            .as_word()
            .as_word()
            .filter(|&x| set.has(x + from)))
            .filter(|it| it.leading_zeros() as usize >= n)
            .get_or_insert_with(|| Box::new(High(Vec::new())))
            .high
            .map(|it| it.unbounded_shr(from.min(64) as u32));
            .map(|it| it.unbounded_shr(from.min(64) as u32));
            .take_while(|&x| x <= last)
            _ => BitSet::first_of_many(n),
            _ => self.all_down(n),
            _ => self.iter().map(|x| n - 1 - x).collect(),
            _ => self.put_high(k, false),
            _ => self.put_high(k, true),
            assert!((0..wide + 70).all(|k| x.has(k) == a.contains(&k)));
            assert!(x.iter().eq(a.iter().copied()) && x.len() == a.len());
            assert_eq!(
            assert_eq!((x.last(), x.is_empty()), (a.last().copied(), a.is_empty()));
            assert_eq!(BitSet::first(n), (0..n).collect());
            assert_eq!(less, x.less(&y));
            assert_eq!(x.and(&y), set(&(&a & &b)));
            assert_eq!(x.less(&y), set(&(&a - &b)));
            assert_eq!(x.meets(&y), !a.is_disjoint(&b));
            assert_eq!(x.or(&y), set(&(&a | &b)));
            assert_eq!(x.turned(wide), a.iter().map(|k| wide - 1 - k).collect());
            assert_eq!(x.up(n), a.iter().map(|k| k + n).collect());
            b.iter().for_each(|&k| less.remove(k));
            false => self.all_up(n),
            false => self.variables_listed(t),
            false => self.with_all(other, op),
            if let Some(x) = self.0.next() {
            if named == 0 || self.terms.flags(t) & FUZZY == 0 {
            if named == 0 || self.terms.flags(t) & FUZZY == 0 || self.lists_what_it_writes(t) {
            let (x, y, n) = (set(&a), set(&b), draw(200));
            let [a, b] = [0, 1].map(|_| BTreeSet::from_iter((0..draw(40)).map(|_| draw(wide))));
            let mut less = x.clone();
            let named = self.terms.mask(t) >> under & set;
            let named = self.terms.mask(t) >> under & set;
            let wide = [8, 64, 65, 130, 400][round % 5];
            None => !self.below_many(t, n).is_empty(),
            None => BitSet::word(self.low.unbounded_shr(n.min(64) as u32)),
            None => other.iter().for_each(|x| self.add(x + n)),
            None => self.below_many(t, n),
            None => self.low,
            None => self.variables_listed(t),
            return BitSet::NONE;
            return self
            return self.free(t, false).map(|x| x as usize).collect();
            return;
            seed = seed
            self.low
            self.meter.walk(set.words() as u64 / 8);
            self.word_at(k / 64)
            Some(k) => self.high().get(k).copied().unwrap_or(0),
            Some(mask) => BitSet::word(mask & !u64::MAX.unbounded_shl(n.min(64) as u32)),
            Some(mask) => BitSet::word(mask),
            Some(mask) => mask & !u64::MAX.unbounded_shl(n.min(64) as u32) != 0,
            Some(word) => self.low |= word.unbounded_shl(n as u32),
            true => BitSet::word(op(self.low, other.low)),
            true => BitSet::word(self.low.unbounded_shl(n as u32)),
            true => self.variables_among(t, 0, &BitSet::first(n)),
            }
            }
            }
        !self.variables_among_from(t, under, set, from).is_empty()
        (outside
        .collect()
        // (of the variables below 63 the mask never says too little)
        1 + self.high().len()
        all.into_iter().for_each(|k| set.add(k));
        BitSet { low, high }
        BitSet { low, high: None }
        BitSet::of_words((0..n.div_ceil(64)).map(ones))
        BitSet::of_words((0..words).map(|k| op(self.word_at(k), other.word_at(k))))
        BitSet::of_words((skip..self.words()).map(word))
        BitSet::of_words(std::iter::repeat_n(0, skip).chain((0..=self.words()).map(word)))
        crate::check::named_later(tele, &[], |t| self.variables_in(t))
        Each(Bits(self.low), 0, self.high())
        for round in 0..4000 {
        high.resize(high.len().max(k / 64), 0);
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        high.truncate(high.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1));
        high[k / 64 - 1] ^= 1 << (k % 64);
        if !self.terms.rooted(t) {
        if let Some(set) = word.filter(|it| it.leading_zeros() > under) {
        if let Some(set) = word.filter(|it| it.leading_zeros() > under) {
        if self.has(k) == on {
        if self.terms.rooted(t) {
        let (low, mut high) = (words.next().unwrap_or(0), Vec::from_iter(words));
        let (shared, all) = (self.terms.written(t).0, self.terms.loose(t));
        let (skip, by) = (n / 64, (n % 64) as u32);
        let (skip, by) = (n / 64, (n % 64) as u32);
        let before = |k: usize| k.checked_sub(1).map_or(0, |k| self.word_at(k));
        let high = &mut self
        let high = (!high.is_empty()).then(|| Box::new(High(high)));
        let last = set.last().and_then(|it| it.checked_sub(from));
        let mut draw = |n: usize| {
        let mut named = BitSet::first((all - shared) as usize).up(shared as usize);
        let mut seed = 7u64;
        let mut set = BitSet::NONE;
        let ones = self.high().iter().map(|w| w.count_ones());
        let ones = |k: usize| !u64::MAX.unbounded_shl((n - 64 * k).min(64) as u32);
        let outside = (self.free(t, false)).filter_map(|x| Some(x.checked_sub(under)? as usize));
        let set = |it: &BTreeSet<usize>| BitSet::from_iter(it.iter().copied());
        let Some(last) = last.filter(|_| self.terms.loose(t) > under) else {
        let word = if k < 64 {
        let word = self.high().last().copied().unwrap_or(self.low);
        let word = set
        let word = set
        let word = |k| self.word_at(k) << by | before(k).unbounded_shr(64 - by);
        let word = |k| self.word_at(k) >> by | self.word_at(k + 1).unbounded_shl(64 - by);
        let words = self.words().max(other.words());
        loop {
        match k {
        match k {
        match k.checked_sub(1) {
        match n < self.terms.loose(t) as usize {
        match n {
        match n {
        match other
        match self.high {
        match self.high.is_none() && (self.low == 0 || self.low.leading_zeros() as usize >= n) {
        match self.high.is_none() && other.high.is_none() {
        match self.terms.exact_mask(t) {
        match self.terms.exact_mask(t) {
        match self.terms.exact_mask(t) {
        named
        ones.fold(self.low.count_ones(), |a, b| a + b) as usize
        self.among_many(t, under, set, from)
        self.down(0)
        self.high.as_ref().map_or(&[], |it| &it.0)
        self.high.is_none().then_some(self.low)
        self.high.take_if(|it| it.0.is_empty());
        self.low & other.low != 0 || (self.high().iter().zip(other.high())).any(|(a, b)| a & b != 0)
        self.low == 0 && self.high.is_none()
        self.meter.walk(u64::from(set.words() >= 8));
        self.names_among_many(t, under, set, from)
        self.terms.rooted(t) && self.terms.written(t).2.is_some()
        self.variables_among_from(t, under, set, 0)
        self.with(other, |a, b| a & !b)
        self.with(other, |a, b| a & b)
        self.with(other, |a, b| a | b)
        self.written(t, false).for_each(|x| named.add(x as usize));
        set
        Some(64 * self.high().len() + word.checked_ilog2()? as usize)
        word >> (k % 64) & 1 == 1
        {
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
        } else {
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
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
    #[inline(always)]
    #[inline(always)]
    #[test]
    /// Adds `other.up(n)`.
    /// Each number plus `n`.
    /// Each x becomes n − 1 − x; all must be below `n`.
    /// For each entry of a telescope, whether a later one names it.
    /// How many words it takes.
    /// It names one of the innermost `n` variables.
    /// The numbers below `n`.
    /// The one word that holds it all, if one does.
    /// The same of `set.down(from)`.
    /// The variables of `t` that are among the innermost `n`.
    /// The variables of `t` that lie outside the innermost `under`, each less `under`, and are in the set.
    /// The variables that a text names, written out or shared by a blank: exact, whatever its mask says.
    /// Those from `n` on, each less `n`.
    /// Whether `variables_among_from` finds any.
    fn all_down(&self, n: usize) -> BitSet {
    fn all_up(&self, n: usize) -> BitSet {
    fn among_many(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> BitSet {
    fn below_many(&mut self, t: Tm, n: usize) -> BitSet {
    fn clone(&self) -> BitSet {
    fn first_of_many(n: usize) -> BitSet {
    fn from_iter<I: IntoIterator<Item = usize>>(all: I) -> BitSet {
    fn high(&self) -> &[u64] {
    fn it_is_a_set_at_any_width() {
    fn lists_what_it_writes(&self, t: Tm) -> bool {
    fn names_among_many(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> bool {
    fn next(&mut self) -> Option<usize> {
    fn of_words(mut words: impl Iterator<Item = u64>) -> BitSet {
    fn put_high(&mut self, k: usize, on: bool) {
    fn variables_listed(&mut self, t: Tm) -> BitSet {
    fn with(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
    fn with_all(&self, other: &BitSet, op: fn(u64, u64) -> u64) -> BitSet {
    fn word_at(&self, k: usize) -> u64 {
    high: Option<Box<High>>,
    low: u64,
    pub const fn word(low: u64) -> BitSet {
    pub const NONE: BitSet = BitSet::word(0);
    pub fn add(&mut self, k: usize) {
    pub fn add_up(&mut self, other: &BitSet, n: usize) {
    pub fn and(&self, other: &BitSet) -> BitSet {
    pub fn as_word(&self) -> Option<u64> {
    pub fn down(&self, n: usize) -> BitSet {
    pub fn first(n: usize) -> BitSet {
    pub fn has(&self, k: usize) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn iter(&self) -> Each<'_> {
    pub fn last(&self) -> Option<usize> {
    pub fn len(&self) -> usize {
    pub fn less(&self, other: &BitSet) -> BitSet {
    pub fn meets(&self, other: &BitSet) -> bool {
    pub fn named_later(&mut self, tele: &[Tm]) -> Vec<bool> {
    pub fn names_among_from(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> bool {
    pub fn names_inner(&mut self, t: Tm, n: usize) -> bool {
    pub fn or(&self, other: &BitSet) -> BitSet {
    pub fn remove(&mut self, k: usize) {
    pub fn turned(&self, n: usize) -> BitSet {
    pub fn up(&self, n: usize) -> BitSet {
    pub fn variables_among(&mut self, t: Tm, under: u32, set: &BitSet) -> BitSet {
    pub fn variables_among_from(&mut self, t: Tm, under: u32, set: &BitSet, from: usize) -> BitSet {
    pub fn variables_below(&mut self, t: Tm, n: usize) -> BitSet {
    pub fn variables_in(&mut self, t: Tm) -> BitSet {
    pub fn words(&self) -> usize {
    type Item = usize;
    use std::collections::BTreeSet;
    use super::BitSet;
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
#[cfg(test)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Default, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A set of small numbers: places of a telescope, level parameters, variables. The first 64 lie in a word, the others on the heap.
/// The numbers of a set, the least first.
/// The words behind the first. The last is not zero, so that equal sets are alike.
impl BitSet {
impl Clone for BitSet {
impl FromIterator<usize> for BitSet {
impl Iterator for Each<'_> {
impl Machine<'_> {
mod tests {
pub struct BitSet {
pub struct Each<'a>(Bits, usize, &'a [u64]);
struct High(Vec<u64>);
use crate::close::Bits;
use crate::machine::Machine;
use crate::term::{FUZZY, Tm};
}
}
}
}
}
}
}
