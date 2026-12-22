

















            fold(x ^ w, 0x9E37_79B9_7F4A_7C15) ^ w.rotate_left(32),
            fold(y ^ !w, 0x7F4A_7C15_9E37_79B9) ^ x,
        &self.0[k]
        [
        ]
        all
        all
        all.sort_unstable();
        all.sort_unstable_by_key(|it| it.0);
        bytes.iter().for_each(|&b| self.write_u64(b.into()));
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Borrow<Q>,
        K: Ord + Copy,
        K: Ord,
        let mut all = Vec::from_iter(&self.0);
        let mut all = Vec::from_iter(self.0.iter().copied());
        let z = u128::from(a) * u128::from(b);
        Map(HashMap::default())
        Map(HashMap::from_iter(all))
        self.0 = (self.0.rotate_left(26) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0.capacity()
        self.0.clear()
        self.0.clear()
        self.0.contains(k)
        self.0.contains_key(k)
        self.0.entry(k)
        self.0.extend(all)
        self.0.extend(all)
        self.0.get(k)
        self.0.get_mut(k)
        self.0.insert(k)
        self.0.insert(k, v)
        self.0.is_disjoint(&other.0)
        self.0.is_empty()
        self.0.is_empty()
        self.0.iter().any(look)
        self.0.iter().any(|(k, v)| look(k, v))
        self.0.len()
        self.0.len()
        self.0.remove(k)
        self.0.remove(k)
        self.0.retain(keep)
        self.0.retain(|k, v| keep(k, v))
        self.0.rotate_left(26)
        self.0.shrink_to(n)
        self.0.shrink_to(n)
        self.write_u64(w as u64);
        self.write_u64(w.into());
        Set(HashSet::default())
        Set(HashSet::from_iter(all))
        z as u64 ^ (z >> 64) as u64
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    /// `look` only looks: it is called in table order.
    /// `look` only looks: it is called in table order.
    /// In order.
    /// In the order of the keys.
    fn default() -> Self {
    fn default() -> Self {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, all: I) {
    fn extend<I: IntoIterator<Item = K>>(&mut self, all: I) {
    fn finish(&self) -> u64 {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(all: I) -> Self {
    fn from_iter<I: IntoIterator<Item = K>>(all: I) -> Self {
    fn index(&self, k: &K) -> &V {
    fn write(&mut self, bytes: &[u8]) {
    fn write_u32(&mut self, w: u32) {
    fn write_u64(&mut self, w: u64) {
    fn write_usize(&mut self, w: usize) {
    let (whole, rest) = bytes.as_chunks();
    let fold = |a: u64, b: u64| {
    let last = rest.iter().fold(1, |w, &b| w << 8 | u64::from(b));
    let words = whole.iter().map(|&c| u64::from_le_bytes(c)).chain([last]);
    pub fn any(&self, look: impl Fn(&K) -> bool) -> bool {
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
    pub fn capacity(&self) -> usize {
    pub fn clear(&mut self) {
    pub fn clear(&mut self) {
    pub fn contains<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    pub fn entry(&mut self, k: K) -> Entry<'_, K, V> {
    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    pub fn insert(&mut self, k: K) -> bool {
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
    pub fn is_disjoint(&self, other: &Self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn len(&self) -> usize {
    pub fn len(&self) -> usize {
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> bool
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool) {
    pub fn retain(&mut self, keep: impl Fn(&K, &V) -> bool) {
    pub fn shrink_to(&mut self, n: usize) {
    pub fn shrink_to(&mut self, n: usize) {
    pub fn sorted(&self) -> Vec<(&K, &V)>
    pub fn sorted(&self) -> Vec<K>
    type Output = V;
    where
    where
    where
    where
    where
    where
    where
    where
    words.fold([bytes.len() as u64; 2], |[x, y], w| {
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
    })
    };
#![expect(clippy::disallowed_types, reason = "the types that wrap them")]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Maps and sets of words, hashed by multiplication. They cannot be walked in table order, which is an accident.
/// A hash of 128 bits, with no key. Callers take it for the bytes: a collision gives a tactic's answer to another call, which the kernel
/// judges.
impl Hasher for Words {
impl<K, V> Default for Map<K, V> {
impl<K, V> Map<K, V> {
impl<K: Eq + Hash, V> Extend<(K, V)> for Map<K, V> {
impl<K: Eq + Hash, V> FromIterator<(K, V)> for Map<K, V> {
impl<K: Eq + Hash, V> Map<K, V> {
impl<K: Eq + Hash, V> std::ops::Index<&K> for Map<K, V> {
impl<K: Eq + Hash> Extend<K> for Set<K> {
impl<K: Eq + Hash> FromIterator<K> for Set<K> {
impl<K: Eq + Hash> Set<K> {
impl<K> Default for Set<K> {
impl<K> Set<K> {
pub fn wide(bytes: &[u8]) -> [u64; 2] {
pub struct Map<K, V>(HashMap<K, V, BuildHasherDefault<Words>>);
pub struct Set<K>(HashSet<K, BuildHasherDefault<Words>>);
pub struct Words(u64);
use std::borrow::Borrow;
use std::collections::hash_map::{Entry, HashMap};
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hash, Hasher};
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
