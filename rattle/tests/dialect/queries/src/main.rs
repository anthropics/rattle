// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a map or a set takes for a key.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ffi::{CString, OsStr, OsString};
use std::hash::Hash;
use std::path::Path;
use std::rc::Rc;

#[derive(PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Id(u32);

impl Borrow<u32> for Id {
    fn borrow(&self) -> &u32 {
        &self.0
    }
}

struct Cache<K, V>(HashMap<K, V>);

impl<K: Hash + Eq, V> Cache<K, V> {
    fn get<Q: Hash + Eq + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(key)
    }

    fn count(&self, keys: &[K]) -> usize {
        keys.iter().filter(|key| self.0.contains_key(key)).count()
    }
}

/// A key that borrows only as itself decides the query's type, so the query is coerced.
fn coerced() {
    let (hashed, ordered) = (HashMap::from([(1u64, 'a')]), BTreeMap::from([(1u64, 'a')]));
    let mut key = 0;
    let unique = &mut key;
    assert!(hashed.get(unique).is_none() && ordered.get(unique).is_none());
    *unique += 1;
    assert!(hashed[unique] == 'a' && ordered[unique] == 'a');
    *unique += 1;

    assert!(hashed.contains_key(&&&1) && ordered.contains_key(&Box::new(1)));
    assert!(hashed[&Rc::new(1)] == 'a' && HashMap::get(&hashed, &&1).is_some());
