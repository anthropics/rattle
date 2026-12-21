// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `BTreeMap` against a sorted list, and the order in which it drops and clones its entries.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::ops::RangeBounds;

struct Random(Cell<u64>);

impl Random {
    fn below(&self, limit: u64) -> u64 {
        self.0.set(
            self.0
                .get()
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1),
        );
        (self.0.get() >> 33) % limit
    }
}

/// Takes each item from a random end.
fn zigzag<T>(mut items: impl DoubleEndedIterator<Item = T>, random: &Random) -> Vec<T> {
    let (mut front, mut back, bias) = (Vec::new(), Vec::new(), random.below(5));
    loop {
        let is_front = random.below(4) < bias;
        let Some(item) = (if is_front {
            items.next()
        } else {
            items.next_back()
        }) else {
            break
        };
        if is_front {
            front.push(item)
        } else {
            back.push(item)
        }
    }
    front.extend(back.into_iter().rev());
    front
}

fn against_a_list<K: Ord + Clone, V: PartialEq + Clone>(
    keys: u64,
    key_of: fn(u64) -> K,
    value_of: fn(u64) -> V,
) {
    let random = &Random(Cell::new(keys));
    let (mut map, mut list) = (BTreeMap::new(), Vec::<(K, V)>::new());

    for round in 0..24 {
        // It grows and shrinks in turn, by random keys and by runs up and down.
        let start = random.below(keys);
        for step in 0..keys / 2 {
            let number = match round / 2 % 3 {
                0 => random.below(keys),
                1 => (start + step) % keys,
                _ => (start + keys - step) % keys,
            };
            let (key, value) = (key_of(number), value_of(step));
            let found = list.binary_search_by(|entry| entry.0.cmp(&key));
            assert!(map.get(&key) == found.ok().map(|index| &list[index].1));

            match (found, round % 2 == 0, random.below(8)) {
                (Ok(index), true, 0) => list[index].1 = map
                    .get_mut(&key)
                    .map(|it| {
                        *it = value;
                        it.clone()
                    })
                    .unwrap(),
                (Ok(index), true, _) =>
                    assert!(map.insert(key, value.clone()) == Some(std::mem::replace(&mut list[index].1, value))),
                (Err(index), true, 0) => list.insert(
                    index,
                    (key.clone(), map.entry(key).or_insert(value).clone()),
                ),
                (Err(index), true, _) => {
                    assert!(map.insert(key.clone(), value.clone()).is_none());
                    list.insert(index, (key, value));
                }
                (Ok(_), false, 0) => assert!(map.pop_first() == Some(list.remove(0))),
                (Ok(_), false, 1) => assert!(map.pop_last() == list.pop()),
                (Ok(index), false, _) =>
                    assert!(map.remove_entry(&key) == Some(list.remove(index))),
                (Err(_), false, _) => assert!(map.remove(&key).is_none()),
            }
        }

        for _ in 0..8 {
            let (one, other) = (key_of(random.below(keys)), key_of(random.below(keys)));
            let bound = |key: K| match random.below(3) {
                0 => Included(key),
                1 => Excluded(key),
                _ => Unbounded,
            };
            let owned = |(key, value): (&K, &V)| (key.clone(), value.clone());
            assert!(zigzag(map.iter().map(owned), random) == list);
            assert!(zigzag(map.iter_mut().map(|it| owned((it.0, it.1))), random) == list);
            assert!(map.iter().last().map(owned).as_ref() == list.last());
            assert!(map.values_mut().last() == list.last_mut().map(|entry| &mut entry.1));
            if one < other {
                let range = (bound(one), bound(other));
                let inside = || list
                    .iter()
                    .filter(|entry| range.contains(&entry.0))
                    .cloned();
                assert!(zigzag(map.range(range.clone()), random).into_iter().map(owned).eq(inside()));
                assert!(map.range(range.clone()).last().map(owned) == inside().last());
                let lent = zigzag(map.range_mut(range.clone()), random);
                assert!(lent.into_iter().map(|(key, value)| owned((key, value))).eq(inside()));
            }
        }

        let (mut changed, key, value) = (map.clone(), key_of(random.below(keys)), value_of(0));
        assert!(changed == map);
        let is_same = changed.insert(key, value.clone()) == Some(value);
        assert!((changed == map) == is_same);

        let mut upper = map.split_off(&key_of(random.below(keys)));
        upper.extend(list.iter().step_by(7).cloned());
        map.append(&mut upper);
        if round % 5 == 4 {
            let (ours, theirs) = (Random(Cell::new(round)), Random(Cell::new(round)));
            map.retain(|_, _| ours.below(4) > 0);
            list.retain(|_| theirs.below(4) > 0);
        }
        assert!(map.len() == list.len() && zigzag(map.clone().into_iter(), random) == list);
    }
}

/// Collects two maps and appends one, whose keys start anywhere up to the other's end. Then it takes the result apart.
fn collects_and_appends() {
    const COUNTS: [u32; 11] = [0, 1, 14, 16, 49, 63, 64, 127, 129, 700, 4200];

    let random = &Random(Cell::new(1));
    for (ours, theirs) in COUNTS
        .into_iter()
        .flat_map(|ours| COUNTS.map(|theirs| (ours, theirs)))
    {
        for start in [2 * ours, 2 * ours.saturating_sub(1), ours, 1] {
            let lower = (0..ours).rev().map(|index| (2 * index, Box::new(false)));
            let upper = (0..theirs).map(|index| (start + 2 * index, Box::new(true)));
            let mut list: Vec<_> = upper.clone().chain(lower.clone()).collect();
            list.sort_by_key(|entry| entry.0);
            list.dedup_by_key(|entry| entry.0);

            let (mut map, mut other): (BTreeMap<_, _>, BTreeMap<_, _>) = (
                lower.collect(),
                upper.collect(),
            );
            map.append(&mut other);
            assert!(other.is_empty() && other.iter().next().is_none() && map.len() == list.len());
            list.retain(|(key, value)| {
                assert!(map.get(key) == Some(value));
                random.below(2) == 0 || map.remove(key).is_none()
            });
            assert!(zigzag(map.into_iter(), random) == list);
        }
    }
}

/// Deals stretches of keys to one map, another or both, and appends the second.
fn appends_stretches<const WORDS: usize>() {
    let random = &Random(Cell::new(2));
    for round in 0..300 {
        let (count, longest) = (
            random.below([20, 150, 2000][round % 3]),
            [1, 9, 70, 200][round % 4],
        );
        let (new, shared) = (random.below(9), random.below(4));

        let (mut map, mut other, mut list) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
        let (mut until, mut draw) = (0, 0);
        for key in 0..count {
            if key == until {
                (until, draw) = (key + 1 + random.below(longest), random.below(10));
            }
            if draw >= new {
                map.insert(Box::new(key), [0; WORDS]);
            }
            if draw < new + shared {
                other.insert(Box::new(key), [key; WORDS]);
            }
            list.push((
                Box::new(key),
                [if draw < new + shared { key } else { 0 }; WORDS],
            ));
        }

        map.append(&mut other);
        assert!(other.is_empty() && map.len() == list.len());
        assert!(list.into_iter().all(|entry| map.remove_entry(&entry.0) == Some(entry)));
    }
}

/// Each way to an empty map leaves one that can gain levels and lose them again, whether or not it has a block.
fn starts_empty<V: Clone + PartialEq>(count: u32, value: V) {
    let mut emptied = BTreeMap::from([(0, value.clone())]);
    let rest = emptied.split_off(&1);
    emptied.pop_first();

    for mut map in [BTreeMap::new(), emptied.clone(), emptied, rest, [].into()] {
        map.extend((0..count).rev().map(|key| (key, value.clone())));
        assert!(map.keys().copied().eq(0..count));
        assert!((0..count).all(|key| map.remove(&key) == Some(value.clone())) && map.is_empty());
    }
}

/// The keys slide up and then back down, so the node's room moves from end to end.
fn as_a_window<const WORDS: usize>(len: u64) {
    let mut map = BTreeMap::new();
    map.extend((0..len).map(|key| (key, [key; WORDS])));
    let up = (0..80).map(|low| (low, low + len));
    let down = (0..80).rev().map(|low| (low + len, low));
    for (old, new) in up.chain(down) {
        assert!(map.remove(&old) == Some([old; WORDS]));
        assert!(map.insert(new, [new; WORDS]).is_none());
    }
    assert!(map.into_iter().eq((0..len).map(|key| (key, [key; WORDS]))));
}

/// Each way to get an occupied entry, and then each thing to do with it.
fn holds_entries(len: u64) {
    let random = Random(Cell::new(len));
    let mut list: Vec<_> = (0..len).map(|key| (key, Box::new(key))).collect();
    let mut map: BTreeMap<_, _> = list.iter().cloned().collect();
    while !list.is_empty() {
        let any = random.below(list.len() as u64) as usize;
        let (key, value) = list[any].clone();
        let (index, mut entry) = match random.below(4) {
            0 => (0, map.first_entry().unwrap()),
            1 => (list.len() - 1, map.last_entry().unwrap()),
            2 => (any, map.entry(key).insert_entry(value)),
            _ => {
                map.remove(&key);
                (any, map.entry(key).insert_entry(value))
            }
        };

        **entry.get_mut() += 1;
        *list[index].1 += 1;
        assert!((entry.key(), entry.get()) == (&list[index].0, &list[index].1));
        match random.below(3) {
            0 => assert!(entry.remove_entry() == list.remove(index)),
            1 => assert!(*entry.into_mut() == list[index].1),
            _ => {}
        }
    }
    assert!(map.first_entry().is_none() && map.last_entry().is_none());
}

fn sends_an_entry_whose_key_is_not_sync() {
    let mut map = BTreeMap::from([(Cell::new(1), 2)]);
    let Entry::Occupied(entry) = map.entry(Cell::new(1)) else {
        unreachable!()
    };
    std::thread::scope(|scope| {
        scope.spawn(move || assert!(entry.key().get() + entry.remove() == 3));
    });
    assert!(map.is_empty());
}

/// Equal keys are told apart by their addresses.
fn keeps_the_last_of_equal_keys<const N: usize>() {
    let random = Random(Cell::new(N as u64));
    let keys: [u64; N] = std::array::from_fn(|_| random.below(N as u64));
    let built = BTreeSet::from(std::array::from_fn::<_, N, _>(|index| &keys[index]));

    let mut replaced = BTreeSet::new();
    for (index, key) in keys.iter().enumerate() {
        let earlier = keys[..index].iter().rfind(|other| *other == key);
        assert!(replaced.replace(key).map(std::ptr::from_ref) == earlier.map(std::ptr::from_ref));
    }
    assert!(built == replaced);
    assert!(built.iter().zip(&replaced).all(|(one, other)| std::ptr::eq(*one, *other)));
}

/// The sets are made of stretches, so that whole leaves of one fall between keys of the other.
fn combines_sets<K: Ord + Clone>(key_of: impl Fn(u64) -> K) {
    let random = Random(Cell::new(7));
    let all: Vec<K> = (0..3000).map(key_of).collect();
    let any_set = || {
        let mut set = BTreeSet::new();
        for _ in 0..random.below(4) {
            let (start, step, len) = (
                random.below(3000),
                1 + random.below(3),
                1 << random.below(12),
            );
