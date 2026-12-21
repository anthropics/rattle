
















        &self.0
        K: Borrow<Q>,
        keys.iter().filter(|key| self.0.contains_key(key)).count()
        self.0.get(key)
    *unique += 1;
    *unique += 1;
    assert!(!names.contains(unique));
    assert!(!ordered.contains_key(&Default::default()));
    assert!([1, 2].iter().filter(|it| seen.contains(it)).count() == 1);
    assert!(boxes.contains(&1) && shared.contains(&1) && lent.contains(&1) && lent.contains(&&1));
    assert!(cache.get(&1) == Some(&'a') && cache.count(&[Id(1), Id(2)]) == 1);
    assert!(hashed.contains_key(&&&1) && ordered.contains_key(&Box::new(1)));
    assert!(hashed.contains_key(&1u8.into()) && ordered[&"1".parse().unwrap()] == 'a');
    assert!(hashed.get(unique).is_none() && ordered.get(unique).is_none());
    assert!(hashed[&Rc::new(1)] == 'a' && HashMap::get(&hashed, &&1).is_some());
    assert!(hashed[unique] == 'a' && ordered[unique] == 'a');
    assert!(ids[&1] == 'a' && ids[&Id(1)] == 'a' && ids.get(&mut 2).is_none());
    assert!(names.contains(unique));
    assert!(owned.contains(OsStr::new("a")) && !owned.contains(OsStr::new("b")));
    assert!(pairs.contains_key(&mut pair) && pairs.contains_key(&mut pair[..]));
    assert!(pairs[&pair] == 'a' && pairs[&pair[..]] == 'a' && pairs.get(&pair[1..]).is_none());
    assert!(paths.contains(Path::new("a")) && terminated.contains(c"a"));
    borrowed();
    coerced();
    fn borrow(&self) -> &u32 {
    fn count(&self, keys: &[K]) -> usize {
    fn get<Q: Hash + Eq + ?Sized>(&self, key: &Q) -> Option<&V>
    let (hashed, ordered) = (HashMap::from([(1u64, 'a')]), BTreeMap::from([(1u64, 'a')]));
    let boxes: HashSet<Box<u8>> = HashSet::from([Box::new(1)]);
    let cache = Cache(HashMap::from([(Id(1), 'a')]));
    let ids = BTreeMap::from([(Id(1), 'a')]);
    let lent: HashSet<&u8> = HashSet::from([&1]);
    let mut key = 0;
    let mut name = String::from("a");
    let mut pair = [1, 2];
    let mut seen = HashSet::new();
    let names = BTreeSet::from([String::from("a")]);
    let owned: HashSet<OsString> = HashSet::from([OsString::from("a")]);
    let pairs = HashMap::from([([1u8, 2], 'a')]);
    let paths: BTreeSet<&Path> = BTreeSet::from([Path::new("a")]);
    let shared: BTreeSet<Rc<u8>> = BTreeSet::from([Rc::new(1)]);
    let terminated: HashSet<CString> = HashSet::from([CString::new("a").unwrap()]);
    let unique = &mut key;
    let unique = &mut name;
    seen.insert(1);
    system_text();
    unique.push('b');
    where
    {
    }
    }
    }
#[derive(PartialEq, Eq, Hash, PartialOrd, Ord)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a map or a set takes for a key.
/// A key that borrows only as itself decides the query's type, so the query is coerced.
/// Otherwise the query does, though a unique reference is still lent.
fn borrowed() {
fn coerced() {
fn main() {
fn system_text() {
impl Borrow<u32> for Id {
impl<K: Hash + Eq, V> Cache<K, V> {
struct Cache<K, V>(HashMap<K, V>);
struct Id(u32);
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ffi::{CString, OsStr, OsString};
use std::hash::Hash;
use std::path::Path;
use std::rc::Rc;
}
}
}
}
}
}
