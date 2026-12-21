// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Maps and sets of words, hashed by multiplication. They cannot be walked in table order, which is an accident.
#![expect(clippy::disallowed_types, reason = "the types that wrap them")]

use std::borrow::Borrow;
use std::collections::HashSet;
use std::collections::hash_map::{Entry, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};

#[derive(Clone)]
pub struct Map<K, V>(HashMap<K, V, BuildHasherDefault<Words>>);

#[derive(Clone)]
pub struct Set<K>(HashSet<K, BuildHasherDefault<Words>>);

impl<K, V> Map<K, V> {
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
    /// `look` only looks: it is called in table order.
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
        self.0.iter().any(|(k, v)| look(k, v))
    }
    pub fn retain(&mut self, keep: impl Fn(&K, &V) -> bool) {
        self.0.retain(|k, v| keep(k, v))
    }
    /// In the order of the keys.
    pub fn sorted(&self) -> Vec<(&K, &V)>
    where
        K: Ord,
    {
        let mut all = Vec::from_iter(&self.0);
        all.sort_unstable_by_key(|it| it.0);
        all
    }
}

impl<K: Eq + Hash, V> Map<K, V> {
    #[inline]
    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(k)
    }
    #[inline]
    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.0.get_mut(k)
    }
    #[inline]
    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains_key(k)
    }
    #[inline]
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }
    #[inline]
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert(k, v)
    }
    pub fn shrink_to(&mut self, n: usize) {
        self.0.shrink_to(n)
    }
    #[inline]
    pub fn entry(&mut self, k: K) -> Entry<'_, K, V> {
        self.0.entry(k)
    }
}

impl<K> Set<K> {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn clear(&mut self) {
        self.0.clear()
    }
    /// `look` only looks: it is called in table order.
    pub fn any(&self, look: impl Fn(&K) -> bool) -> bool {
        self.0.iter().any(look)
    }
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool) {
        self.0.retain(keep)
    }
    /// In order.
    pub fn sorted(&self) -> Vec<K>
    where
        K: Ord + Copy,
    {
        let mut all = Vec::from_iter(self.0.iter().copied());
        all.sort_unstable();
