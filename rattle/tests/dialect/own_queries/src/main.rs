










        *self
        self
        self.0 == key.shown()
        self.0.hash(state)
    all.get(By(key))
    assert!(find(&all, &1) == Some(&'a') && all.get(By(&2)).is_none());
    fn clone(&self) -> Self {
    fn equivalent(&self, key: &K) -> bool {
    fn hash<H: Hasher>(&self, state: &mut H) {
    fn shown(&self) -> &Q;
    fn shown(&self) -> &u8 {
    let all = HashMap::from([(1u8, 'a')]);
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A query of the program's own type.
fn find<'a, K: Eq + Hash + Shows<Q>, Q: Eq + Hash>(all: &'a HashMap<K, char>, key: &Q) -> Option<&'a char> {
fn main() {
impl Shows<u8> for u8 {
impl<K: Shows<Q>, Q: Eq + Hash> LooseEquivalent<K> for By<'_, Q> {
impl<Q: Hash> Hash for By<'_, Q> {
impl<Q> Clone for By<'_, Q> {
impl<Q> Copy for By<'_, Q> {}
struct By<'a, Q>(&'a Q);
trait Shows<Q> {
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::lang::rust::collections::LooseEquivalent;
}
}
}
}
}
}
}
