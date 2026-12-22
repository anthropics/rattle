



































































                .collect::<TextMap<String, u32>>()
                .eq((0..50).map(|k| (k * 2, k * 2)))
                .eq((0..50).map(|k| (k, k * 2 + 1)))
                .eq(b.map_values(|_, v| v + 1).into_sorted())
                .into_sorted()
                .into_sorted()
                .into_sorted()
                .map(|k| (format!("n{k}"), k))
            (0..100)
            (4950, 4950)
            (a.sum(|_, v| *v as usize), b.sum(|_, v| *v as usize)),
            (k, v)
            *v += 1;
            .collect();
            .flat_map(|r| (0..10).map(move |t| t * 10 + r))
            a.map_values(|_, v| v + 1)
            alter(k, v);
            assert!(m.any(|_, v| *v == 99) && !m.any(|_, v| *v == 100));
            evens(a.clone())
            k % 2 == 0
            let v = turn(&k, v);
            m.sorted_by_key(|_, v| rank(*v)).map(|e| *e.1).collect()
            names(&a).filtered(|n| n.len() == 2),
            names(&b).filtered(|n| n.len() == 2)
            pairs(a.clone())
            |m: &TextMap<String, u32>| m.sorted().map(|e| e.0.clone()).collect::<TextSet<_>>();
        &self,
        &self.0[k]
        (a, b)
        (self.0.iter().filter(|(k, v)| look(k, v))).min_by(|a, b| a.0.cmp(b.0))
        (self.into_sorted().filter_map(|(k, v)| Some((turn(k)?, v)))).collect()
        );
        );
        );
        );
        );
        // (the premise: std walks the two in different orders)
        // by a rank that tells them apart, and by one that does not: then by the key
        // under other keys: some dropped; and of two sent to one key, the later in the old order
        // where both have a key, the one taken in stands
        assert!(
        assert!(
        assert!(
        assert!(a.any(|k| *k == 7919) && !a.any(|k| *k == 1));
        assert!(a.into_sorted().eq(b.into_sorted()));
        assert!(a.sorted().eq(b.sorted()) && a.sorted().is_sorted());
        assert!(a.sorted().eq(b.sorted()));
        assert!(a.sorted().eq(b.sorted()));
        assert!(a.sorted().is_sorted_by_key(|(k, _)| *k));
        assert!(doubled(a.clone()).into_sorted().eq(expected));
        assert!(m.sorted().map(|(k, v)| (*k, *v)).eq(expected));
        assert!(s.remove(&1) && !s.remove(&1));
        assert!(s.sorted().copied().eq([3, 4, 5]));
        assert!(set(&[2, 6]).is_disjoint(&s) && !set(&[2, 5]).is_disjoint(&s));
        assert!(small.into_sorted().eq([0, 7919, 2 * 7919]));
        assert_eq!(
        assert_eq!(
        assert_eq!((m[&0], m[&1], m[&2], m.len()), (0, 1, 30, 6));
        assert_eq!((tens(&a), tens(&b)), (expected.clone(), expected));
        assert_eq!(a, b);
        assert_eq!(a, b);
        assert_eq!(a, b);
        assert_eq!(a.filtered(|k| k % 2 == 0), b.filtered(|k| k % 2 == 0));
        assert_eq!(a.least(|_, v| v % 10 == 3), b.least(|_, v| v % 10 == 3));
        assert_eq!(a.least(|_, v| v % 10 == 3), Some((&(3 * 7919), &3)));
        assert_eq!(a.least(|_, v| v % 7 == 3), b.least(|_, v| v % 7 == 3));
        assert_eq!(a.sum(|_, v| *v as usize), b.sum(|_, v| *v as usize));
        assert_eq!(back(&a), (0..100).rev().collect::<Vec<u32>>());
        assert_eq!(back(&a), back(&b));
        assert_eq!(doubled(a.clone()), doubled(b.clone()));
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert_eq!(pairs(a), pairs(b));
        assert_ne!(walk(&a), walk(&b));
        assert_ne!(walk(&a), walk(&b));
        assert_ne!(walk(&a), walk(&b));
        b.clear();
        b.clear();
        b.extend((0..100).rev().map(|k| (k * 7919, k)));
        b.extend((0..100).rev().map(|k| k * 7919));
        f.debug_map().entries(self.sorted()).finish()
        f.debug_set().entries(self.sorted()).finish()
        fn values_by(m: &Map<u32, u32>, rank: impl Fn(u32) -> u32) -> Vec<u32> {
        for (k, v) in &mut self.0 {
        for m in [&a, &b] {
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Ord,
        K: Ord,
        K: Ord,
        K: Ord,
        K: Ord,
        K: Ord,
        let (a, b) = (fill(), fill());
        let (a, b) = two_histories();
        let a: Map<u32, u32> = (0..100).map(|k| (k * 7919, k)).collect();
        let a: Set<u32> = (0..100).map(|k| k * 7919).collect();
        let back = |m| values_by(m, |v| u32::MAX - v);
        let doubled = |m: Map<u32, u32>| m.map_values(|k, v| k + v * 2);
        let evens = |m: Map<u32, u32>| m.rekeyed(|k| (k % 2 == 0).then_some(k / 7919));
        let expected = (0..100).map(|k| (k * 7919, k * 7919 + k * 2));
        let expected = (0..5).map(|k| (k * 2, (k * 2 + 1) * 10));
        let expected: Vec<u32> = (0..10)
        let fill = || {
        let mut b: Map<u32, u32> = (0..10_000).map(|k| (k, k)).collect();
        let mut b: Set<u32> = (0..10_000).collect();
        let mut m: Map<u32, u32> = (0..10).map(|k| (k, k)).collect();
        let mut s = set(&[1, 2, 3]);
        let mut v: Vec<&T> = self.0.iter().collect();
        let mut v: Vec<(&K, &V)> = self.0.iter().collect();
        let mut v: Vec<(&K, &V)> = self.0.iter().filter(|e| keep(e.0)).collect();
        let mut v: Vec<(K, V)> = self.0.into_iter().collect();
        let mut v: Vec<(R, (&K, &V))> = self.0.iter().map(|e| (rank(e.0, e.1), e)).collect();
        let mut v: Vec<T> = self.0.into_iter().collect();
        let names =
        let pairs = |m: Map<u32, u32>| m.rekeyed(|k| Some(k / 7919 / 2));
        let set = |members: &[u32]| members.iter().copied().collect::<Set<u32>>();
        let small = a.filtered(|k| *k < 3 * 7919);
        let tens = |m| values_by(m, |v| v % 10);
        let turned = self.0.into_iter().map(|(k, v)| {
        let walk = |m: &Map<u32, u32>| m.0.keys().copied().collect::<Vec<_>>();
        let walk = |m: &TextMap<String, u32>| m.0.values().copied().collect::<Vec<_>>();
        let walk = |s: &Set<u32>| s.0.iter().copied().collect::<Vec<_>>();
        m.absorb([(0, 0), (1, 1)].into_iter().collect());
        m.for_each_value_mut(|_, v| *v *= 10);
        m.retain(|k, v| {
        Map(entries.into_iter().collect())
        Map(HashMap::default())
        Map(HashMap::with_capacity_and_hasher(n, FixedState::default()))
        Map(turned.collect())
        rank: impl Fn(&K, &V) -> R,
        s.absorb(set(&[5]));
        s.absorb_copies(&set(&[3, 4]));
        s.retain(|t| *t != 2);
        S: Default,
        S: Default,
        S: Default,
        self.0 == other.0
        self.0 == other.0
        self.0.capacity()
        self.0.capacity()
        self.0.clear()
        self.0.clear()
        self.0.contains(t)
        self.0.contains_key(k)
        self.0.entry(k)
        self.0.extend(entries)
        self.0.extend(members)
        self.0.extend(other.0)
        self.0.extend(other.0)
        self.0.extend(other.0.iter().cloned())
        self.0.get(k)
        self.0.get_mut(k)
        self.0.insert(k, v)
        self.0.insert(t)
        self.0.is_disjoint(&other.0)
        self.0.is_empty()
        self.0.is_empty()
        self.0.iter().any(look)
        self.0.iter().any(|(k, v)| look(k, v))
        self.0.iter().map(|(k, v)| measure(k, v)).sum()
        self.0.len()
        self.0.len()
        self.0.remove(k)
        self.0.remove(t)
        self.0.retain(keep)
        self.0.retain(keep)
        self.0.try_reserve(more)
        Self::default()
        Self::default()
        Set(HashSet::default())
        Set(members.into_iter().collect())
        Set(self.0.iter().filter(|t| keep(t)).cloned().collect())
        T: Borrow<Q>,
        T: Borrow<Q>,
        T: Clone,
        T: Clone,
        T: Ord,
        T: Ord,
        v.into_iter()
        v.into_iter()
        v.into_iter()
        v.into_iter()
        v.into_iter()
        v.into_iter().map(|(_, e)| e)
        v.sort_unstable();
        v.sort_unstable();
        v.sort_unstable_by(|a, b| (&a.0, a.1.0).cmp(&(&b.0, b.1.0)));
        v.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        }
        }
        }
        });
        });
        };
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> impl Iterator<Item = (&K, &V)>
    /// A copy of the members `keep` says to; `keep` only looks.
    /// answer is still the same from run to run.
    /// anything else.
    /// filled alike; they answer alike.
    /// grown large and emptied first, so that its table is laid out otherwise.
    /// Keeps the entries `keep` says to. It may alter the value it is shown, and only looks at
    /// Keeps the members `keep` says to; `keep` only looks.
    /// key that was there, should equal keys differ in anything).
    /// Lets `alter` alter each value in turn; it only looks at anything else.
    /// Of the entries that satisfy `look`, which only looks, the one with the least key. For a
    /// search whose match is unique by an invariant kept elsewhere: if the invariant goes, the
    /// Takes in a copy of every member of `other`.
    /// Takes in every entry of `other`; where both have a key, `other`'s value stands (under the
    /// Takes in every member of `other`.
    /// The entries in the order of `rank`, which only looks; those of one rank in the order of
    /// The entries in the order of their keys.
    /// The entries themselves, in the order of their keys.
    /// The entries under other keys, without those `turn` drops. They are taken in the order of
    /// The entries whose key `keep` accepts, in the order of their keys; `keep` only looks.
    /// The members in their order.
    /// The members themselves, in their order.
    /// The same keys, each with what `turn` makes of its value; `turn` only looks at anything else.
    /// The sum of `measure` over the entries. (Integers: a sum of floats depends on its order.)
    /// their keys.
    /// their old keys, so that of two sent to one key the later's value stands.
    /// Two seeded tables have two seeds, so `std` walks them in different orders though they were
    /// Two tables with the same entries and other histories: put in the other way round, and one
    /// Whether `t` was new.
    /// Whether `t` was there.
    /// Whether some entry satisfies `look`, which only looks (see the module).
    /// Whether some member satisfies `look`, which only looks (see the module).
    clippy::disallowed_types,
    fn default() -> Self {
    fn default() -> Self {
    fn edits_of_the_whole_table() {
    fn eq(&self, other: &Self) -> bool {
    fn eq(&self, other: &Self) -> bool {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
    fn extend<I: IntoIterator<Item = T>>(&mut self, members: I) {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
    fn from_iter<I: IntoIterator<Item = T>>(members: I) -> Self {
    fn index(&self, k: &Q) -> &V {
    fn two_histories() -> (Map<u32, u32>, Map<u32, u32>) {
    fn what_a_map_answers_does_not_follow_its_table() {
    fn what_a_seeded_table_answers_does_not_follow_its_seed() {
    fn what_a_set_answers_does_not_follow_its_table() {
    for Map<K, V, S>
    pub fn absorb(&mut self, other: Map<K, V, S>) {
    pub fn absorb(&mut self, other: Set<T, S>) {
    pub fn absorb_copies(&mut self, other: &Set<T, S>)
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
    pub fn any(&self, look: impl Fn(&T) -> bool) -> bool {
    pub fn capacity(&self) -> usize {
    pub fn capacity(&self) -> usize {
    pub fn clear(&mut self) {
    pub fn clear(&mut self) {
    pub fn contains<Q: ?Sized + Eq + Hash>(&self, t: &Q) -> bool
    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    pub fn entry(&mut self, k: K) -> hash_map::Entry<'_, K, V> {
    pub fn filtered(&self, keep: impl Fn(&T) -> bool) -> Set<T, S>
    pub fn for_each_value_mut(&mut self, alter: impl Fn(&K, &mut V)) {
    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
    pub fn insert(&mut self, t: T) -> bool {
    pub fn into_sorted(self) -> std::vec::IntoIter<(K, V)>
    pub fn into_sorted(self) -> std::vec::IntoIter<T>
    pub fn is_disjoint(&self, other: &Self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn least(&self, look: impl Fn(&K, &V) -> bool) -> Option<(&K, &V)>
    pub fn len(&self) -> usize {
    pub fn len(&self) -> usize {
    pub fn map_values<V2>(self, turn: impl Fn(&K, V) -> V2) -> Map<K, V2, S>
    pub fn new() -> Self {
    pub fn new() -> Self {
    pub fn rekeyed<K2: Eq + Hash>(self, mut turn: impl FnMut(K) -> Option<K2>) -> Map<K2, V, S>
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, t: &Q) -> bool
    pub fn retain(&mut self, keep: impl Fn(&K, &mut V) -> bool) {
    pub fn retain(&mut self, keep: impl Fn(&T) -> bool) {
    pub fn sorted(&self) -> std::vec::IntoIter<&T>
    pub fn sorted(&self) -> std::vec::IntoIter<(&K, &V)>
    pub fn sorted_by_key<R: Ord>(
    pub fn sorted_where(&self, keep: impl Fn(&K) -> bool) -> std::vec::IntoIter<(&K, &V)>
    pub fn sum(&self, measure: impl Fn(&K, &V) -> usize) -> usize {
    pub fn try_reserve(&mut self, more: usize) -> Result<(), TryReserveError> {
    pub fn with_capacity(n: usize) -> Self {
    reason = "the one place that names std's tables: the types that wrap them"
    type Output = V;
    use super::*;
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
    {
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
#![expect(
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!   [`Map::map_values`], [`Map::rekeyed`]).
//!   then the keys ([`Map::sorted_by_key`]);
//! - a walk in the order of the keys ([`Map::sorted`], [`Map::into_sorted`]), or of a rank and
//! - edits of the whole table ([`Map::retain`], [`Map::for_each_value_mut`], [`Map::absorb`],
//! - questions whose answer has no order ([`Map::any`], [`Map::sum`], [`Map::least`]);
//! `antt-elab` and `antt` it forbids `std`'s two types. The types stand in this crate because it is
//! `clippy.toml` holds the rule: in `antt-text`,
//! `Fn`, so that one cannot write to what it captured; but it can
//! `PartialEq`, `Hash` and `Ord` are likewise called in an order that follows the table, when
//! a table is copied, dropped, compared, grown or sorted. And [`Map::capacity`] tells a table's history, though not its order. What
//! accident too. [`Map`] and [`Set`] are `std`'s tables behind a type with the lookups and edits
//! antt uses and NO iteration: no `iter`, `keys`, `values`, `drain` or `IntoIterator`. In its place:
//! cannot be walked. It does sharpen what is left open above: on the fixed hasher the order a
//! closure might show is the same in every run of one build; on the seeded one it differs from
//! closures those take are called in table order, and `any` stops at the first yes. They are
//! collide. A seed is no harm to
//! for keys that are antt's own (ids, positions). For keys that a text chooses (names, strings,
//! Hash maps and sets that cannot be walked in table order.
//! hasher's seed, of the table's layout in this version of `std`, of the history of inserts and
//! it. The kernel does not.
//! named, the order arena nodes are built in and so step counts and cache bytes) is then an
//! needs to be walked often, in order, wants a `BTreeMap` or a vector in the first place.
//! node. They are for closures that only look: one that builds, prints, counts steps or fails
//! removals, of the capacity a cleared table kept. Anything that follows it (which error is
//! reproducibility behind these types, since it can show only through an order, and the order
//! run to run.
//! still show the order through a cell, or through `Terms::add`, which takes `&self` and builds a
//! The hasher. By default the kernel's fixed one ([`FixedState`]), seeded by nothing and cheap:
//! the lowest one outside the trusted base: it uses them, and so do `antt-elab` and `antt` above
//! The order in which `std`'s `HashMap` and `HashSet` hand out their entries is an accident: of the
//! wants a sorted walk. The keys' and values' own `Clone`, `Drop`,
//! what is built of them), `std`'s seeded one ([`TextMap`], [`TextSet`]), which a text cannot make
//! What this does not close. But for [`Map::rekeyed`]'s, which is called in key order, the
/// (As [`Map::new`].)
/// (On the default hasher alone, as `std`'s `new` is, so that `Map::new()` needs no annotation; a
/// [`TextMap`] is made by `default()`.)
/// `std`'s hasher, seeded anew in every process: for a table whose keys a TEXT chooses (names,
/// A [`Map`] keyed on what a text chooses.
/// A [`Set`] of what a text chooses.
/// A hash map with no iteration (see the module).
/// A hash set with no iteration (see the module).
/// every lookup walks them all (see the module).
/// In the members' order (as [`Map`]'s).
/// In the order of the keys: a `Debug` text is compared, hashed and read like any other output.
/// strings). On the fixed hasher a text can choose forty thousand names with one hash, and then
impl<K, V, S: Default> Default for Map<K, V, S> {
impl<K, V, S> Map<K, V, S> {
impl<K, V> Map<K, V> {
impl<K: Eq + Hash + Borrow<Q>, Q: ?Sized + Eq + Hash, V, S: BuildHasher> std::ops::Index<&Q>
impl<K: Eq + Hash, V, S: BuildHasher + Default> FromIterator<(K, V)> for Map<K, V, S> {
impl<K: Eq + Hash, V, S: BuildHasher> Extend<(K, V)> for Map<K, V, S> {
impl<K: Eq + Hash, V, S: BuildHasher> Map<K, V, S> {
impl<K: Eq + Hash, V: Eq, S: BuildHasher> Eq for Map<K, V, S> {}
impl<K: Eq + Hash, V: PartialEq, S: BuildHasher> PartialEq for Map<K, V, S> {
impl<K: Ord + fmt::Debug, V: fmt::Debug, S> fmt::Debug for Map<K, V, S> {
impl<T, S: Default> Default for Set<T, S> {
impl<T, S> Set<T, S> {
impl<T: Eq + Hash, S: BuildHasher + Default> FromIterator<T> for Set<T, S> {
impl<T: Eq + Hash, S: BuildHasher> Eq for Set<T, S> {}
impl<T: Eq + Hash, S: BuildHasher> Extend<T> for Set<T, S> {
impl<T: Eq + Hash, S: BuildHasher> PartialEq for Set<T, S> {
impl<T: Eq + Hash, S: BuildHasher> Set<T, S> {
impl<T: Ord + fmt::Debug, S> fmt::Debug for Set<T, S> {
impl<T> Set<T> {
mod tests {
pub struct Map<K, V, S = FixedState>(HashMap<K, V, S>);
pub struct Set<T, S = FixedState>(HashSet<T, S>);
pub type Seeded = std::collections::hash_map::RandomState;
pub type TextMap<K, V> = Map<K, V, Seeded>;
pub type TextSet<T> = Set<T, Seeded>;
use antt_terms::store::FixedState;
use std::borrow::Borrow;
use std::collections::hash_map::{self, HashMap};
use std::collections::{HashSet, TryReserveError};
use std::fmt;
use std::hash::{BuildHasher, Hash};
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
