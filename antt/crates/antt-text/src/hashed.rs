// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hash maps and sets that cannot be walked in table order.
//!
//! The order in which `std`'s `HashMap` and `HashSet` hand out their entries is an accident: of the
//! hasher's seed, of the table's layout in this version of `std`, of the history of inserts and
//! removals, of the capacity a cleared table kept. Anything that follows it (which error is
//! named, the order arena nodes are built in and so step counts and cache bytes) is then an
//! accident too. [`Map`] and [`Set`] are `std`'s tables behind a type with the lookups and edits
//! antt uses and NO iteration: no `iter`, `keys`, `values`, `drain` or `IntoIterator`. In its place:
//!
//! - a walk in the order of the keys ([`Map::sorted`], [`Map::into_sorted`]), or of a rank and
//!   then the keys ([`Map::sorted_by_key`]);
//! - questions whose answer has no order ([`Map::any`], [`Map::sum`], [`Map::least`]);
//! - edits of the whole table ([`Map::retain`], [`Map::for_each_value_mut`], [`Map::absorb`],
//!   [`Map::map_values`], [`Map::rekeyed`]).
//!
//! What this does not close. But for [`Map::rekeyed`]'s, which is called in key order, the
//! closures those take are called in table order, and `any` stops at the first yes. They are
//! `Fn`, so that one cannot write to what it captured; but it can
//! still show the order through a cell, or through `Terms::add`, which takes `&self` and builds a
//! node. They are for closures that only look: one that builds, prints, counts steps or fails
//! wants a sorted walk. The keys' and values' own `Clone`, `Drop`,
//! `PartialEq`, `Hash` and `Ord` are likewise called in an order that follows the table, when
//! a table is copied, dropped, compared, grown or sorted. And [`Map::capacity`] tells a table's history, though not its order. What
//! needs to be walked often, in order, wants a `BTreeMap` or a vector in the first place.
//!
//! The hasher. By default the kernel's fixed one ([`FixedState`]), seeded by nothing and cheap:
//! for keys that are antt's own (ids, positions). For keys that a text chooses (names, strings,
//! what is built of them), `std`'s seeded one ([`TextMap`], [`TextSet`]), which a text cannot make
//! collide. A seed is no harm to
//! reproducibility behind these types, since it can show only through an order, and the order
//! cannot be walked. It does sharpen what is left open above: on the fixed hasher the order a
//! closure might show is the same in every run of one build; on the seeded one it differs from
//! run to run.
//! `clippy.toml` holds the rule: in `antt-text`,
//! `antt-elab` and `antt` it forbids `std`'s two types. The types stand in this crate because it is
//! the lowest one outside the trusted base: it uses them, and so do `antt-elab` and `antt` above
//! it. The kernel does not.

#![expect(
    clippy::disallowed_types,
    reason = "the one place that names std's tables: the types that wrap them"
)]

use antt_terms::store::FixedState;
use std::borrow::Borrow;
use std::collections::hash_map::{self, HashMap};
use std::collections::{HashSet, TryReserveError};
use std::fmt;
use std::hash::{BuildHasher, Hash};

/// A hash map with no iteration (see the module).
#[derive(Clone)]
pub struct Map<K, V, S = FixedState>(HashMap<K, V, S>);

/// A hash set with no iteration (see the module).
#[derive(Clone)]
pub struct Set<T, S = FixedState>(HashSet<T, S>);

/// `std`'s hasher, seeded anew in every process: for a table whose keys a TEXT chooses (names,
/// strings). On the fixed hasher a text can choose forty thousand names with one hash, and then
/// every lookup walks them all (see the module).
pub type Seeded = std::collections::hash_map::RandomState;

/// A [`Map`] keyed on what a text chooses.
pub type TextMap<K, V> = Map<K, V, Seeded>;

/// A [`Set`] of what a text chooses.
pub type TextSet<T> = Set<T, Seeded>;

impl<K, V, S: Default> Default for Map<K, V, S> {
    fn default() -> Self {
        Map(HashMap::default())
    }
}

impl<T, S: Default> Default for Set<T, S> {
    fn default() -> Self {
        Set(HashSet::default())
    }
}

/// (On the default hasher alone, as `std`'s `new` is, so that `Map::new()` needs no annotation; a
/// [`TextMap`] is made by `default()`.)
impl<K, V> Map<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(n: usize) -> Self {
        Map(HashMap::with_capacity_and_hasher(n, FixedState::default()))
    }
}

impl<K, V, S> Map<K, V, S> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    pub fn clear(&mut self) {
        self.0.clear()
    }

    /// Whether some entry satisfies `look`, which only looks (see the module).
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
        self.0.iter().any(|(k, v)| look(k, v))
    }

    /// The sum of `measure` over the entries. (Integers: a sum of floats depends on its order.)
    pub fn sum(&self, measure: impl Fn(&K, &V) -> usize) -> usize {
        self.0.iter().map(|(k, v)| measure(k, v)).sum()
    }

    /// Of the entries that satisfy `look`, which only looks, the one with the least key. For a
    /// search whose match is unique by an invariant kept elsewhere: if the invariant goes, the
    /// answer is still the same from run to run.
    pub fn least(&self, look: impl Fn(&K, &V) -> bool) -> Option<(&K, &V)>
    where
        K: Ord,
    {
        (self.0.iter().filter(|(k, v)| look(k, v))).min_by(|a, b| a.0.cmp(b.0))
    }

    /// Keeps the entries `keep` says to. It may alter the value it is shown, and only looks at
    /// anything else.
    pub fn retain(&mut self, keep: impl Fn(&K, &mut V) -> bool) {
        self.0.retain(keep)
    }

    /// Lets `alter` alter each value in turn; it only looks at anything else.
    pub fn for_each_value_mut(&mut self, alter: impl Fn(&K, &mut V)) {
        for (k, v) in &mut self.0 {
            alter(k, v);
        }
    }

    /// The entries in the order of their keys.
    pub fn sorted(&self) -> std::vec::IntoIter<(&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(&K, &V)> = self.0.iter().collect();
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        v.into_iter()
    }

    /// The entries whose key `keep` accepts, in the order of their keys; `keep` only looks.
    pub fn sorted_where(&self, keep: impl Fn(&K) -> bool) -> std::vec::IntoIter<(&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(&K, &V)> = self.0.iter().filter(|e| keep(e.0)).collect();
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        v.into_iter()
    }

    /// The entries themselves, in the order of their keys.
    pub fn into_sorted(self) -> std::vec::IntoIter<(K, V)>
    where
        K: Ord,
    {
        let mut v: Vec<(K, V)> = self.0.into_iter().collect();
        v.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        v.into_iter()
    }

    /// The entries in the order of `rank`, which only looks; those of one rank in the order of
    /// their keys.
    pub fn sorted_by_key<R: Ord>(
        &self,
        rank: impl Fn(&K, &V) -> R,
    ) -> impl Iterator<Item = (&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(R, (&K, &V))> = self.0.iter().map(|e| (rank(e.0, e.1), e)).collect();
        v.sort_unstable_by(|a, b| (&a.0, a.1.0).cmp(&(&b.0, b.1.0)));
        v.into_iter().map(|(_, e)| e)
    }
}

impl<K: Eq + Hash, V, S: BuildHasher> Map<K, V, S> {
    pub fn try_reserve(&mut self, more: usize) -> Result<(), TryReserveError> {
        self.0.try_reserve(more)
    }

    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(k)
    }

    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.0.get_mut(k)
    }

    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains_key(k)
    }

    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert(k, v)
    }

    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }

    pub fn entry(&mut self, k: K) -> hash_map::Entry<'_, K, V> {
        self.0.entry(k)
    }

    /// Takes in every entry of `other`; where both have a key, `other`'s value stands (under the
    /// key that was there, should equal keys differ in anything).
    pub fn absorb(&mut self, other: Map<K, V, S>) {
        self.0.extend(other.0)
    }

    /// The same keys, each with what `turn` makes of its value; `turn` only looks at anything else.
    pub fn map_values<V2>(self, turn: impl Fn(&K, V) -> V2) -> Map<K, V2, S>
    where
        S: Default,
    {
        let turned = self.0.into_iter().map(|(k, v)| {
            let v = turn(&k, v);
            (k, v)
        });
        Map(turned.collect())
    }

    /// The entries under other keys, without those `turn` drops. They are taken in the order of
    /// their old keys, so that of two sent to one key the later's value stands.
    pub fn rekeyed<K2: Eq + Hash>(self, mut turn: impl FnMut(K) -> Option<K2>) -> Map<K2, V, S>
    where
        K: Ord,
        S: Default,
    {
        (self.into_sorted().filter_map(|(k, v)| Some((turn(k)?, v)))).collect()
    }
}

impl<K: Eq + Hash + Borrow<Q>, Q: ?Sized + Eq + Hash, V, S: BuildHasher> std::ops::Index<&Q>
    for Map<K, V, S>
{
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        &self.0[k]
    }
}

impl<K: Eq + Hash, V, S: BuildHasher + Default> FromIterator<(K, V)> for Map<K, V, S> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        Map(entries.into_iter().collect())
    }
}

impl<K: Eq + Hash, V, S: BuildHasher> Extend<(K, V)> for Map<K, V, S> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        self.0.extend(entries)
    }
}

