































































                        *it = value;
                        it.clone()
                    (key.clone(), map.entry(key).or_insert(value).clone()),
                    .cloned(),
                    .cloned();
                    .filter(|entry| range.contains(&entry.0))
                    .get_mut(&key)
                    .iter()
                    .iter()
                    .map(|it| {
                    .step_by(step as usize)
                    .take(len)
                    .unwrap(),
                    assert!(map.insert(key, value.clone()) == Some(std::mem::replace(&mut list[index].1, value))),
                    assert!(map.insert(key.clone(), value.clone()).is_none());
                    assert!(map.remove_entry(&key) == Some(list.remove(index))),
                    index,
                    list.insert(index, (key, value));
                    })
                &mut kept
                &mut taken
                (any, map.entry(key).insert_entry(value))
                (Err(_), false, _) => assert!(map.remove(&key).is_none()),
                (Err(index), true, 0) => list.insert(
                (Err(index), true, _) => {
                (Ok(_), false, 0) => assert!(map.pop_first() == Some(list.remove(0))),
                (Ok(_), false, 1) => assert!(map.pop_last() == list.pop()),
                (Ok(index), false, _) =>
                (Ok(index), true, 0) => list[index].1 = map
                (Ok(index), true, _) =>
                (until, draw) = (key + 1 + random.below(longest), random.below(10));
                ),
                *value += 1;
                .get()
                .wrapping_add(1),
                .wrapping_mul(6364136223846793005)
                0 => Included(key),
                0 => random.below(keys),
                1 + random.below(3),
                1 << random.below(12),
                1 => (start + step) % keys,
                1 => Excluded(key),
                [if draw < new + shared { key } else { 0 }; WORDS],
                _ => (start + keys - step) % keys,
                _ => Unbounded,
                all[start as usize..]
                assert!(lent.into_iter().map(|(key, value)| owned((key, value))).eq(inside()));
                assert!(map.get(key) == Some(value));
                assert!(map.range(range.clone()).last().map(owned) == inside().last());
                assert!(zigzag(map.range(range.clone()), random).into_iter().map(owned).eq(inside()));
                Box::new(key),
                let inside = || list
                let lent = zigzag(map.range_mut(range.clone()), random);
                let range = (bound(one), bound(other));
                lower.collect(),
                map.insert(Box::new(key), [0; WORDS]);
                map.remove(&key);
                other.insert(Box::new(key), [key; WORDS]);
                random.below(2) == 0 || map.remove(key).is_none()
                random.below(3000),
                upper.collect(),
                }
            ));
            );
            );
            );
            *value += *key + 1;
            *value += 1;
            .collect();
            .count();
            .filter(move |it| keeps(it.1, it.2))
            .iter()
            .iter()
            .map(|it| it.0);
            .map(|key| (key, left.contains(key), right.contains(key)))
            0 => (0, map.first_entry().unwrap()),
            0 => assert!(entry.remove_entry() == list.remove(index)),
            0 => Unbounded,
            1 => (list.len() - 1, map.last_entry().unwrap()),
            1 => assert!(*entry.into_mut() == list[index].1),
            1 | 2 => Included(random.below(len)),
            2 => (any, map.entry(key).insert_entry(value)),
            [1, 9, 70, 200][round % 4],
            _ => Excluded(random.below(len)),
            _ => {
            _ => {}
            assert!($walk.max().map($number) == (0..len).next_back());
            assert!($walk.min().map($number) == (0..len).next());
            assert!(map.get(&key) == found.ok().map(|index| &list[index].1));
            assert!(map.iter().last().map(owned).as_ref() == list.last());
            assert!(map.values_mut().last() == list.last_mut().map(|entry| &mut entry.1));
            assert!(other.is_empty() && other.iter().next().is_none() && map.len() == list.len());
            assert!(zigzag(map.into_iter(), random) == list);
            assert!(zigzag(map.iter().map(owned), random) == list);
            assert!(zigzag(map.iter_mut().map(|it| owned((it.0, it.1))), random) == list);
            back.push(item)
            break
            for (_, value) in zigzag(map.range_mut(range), random) {
            front.push(item)
            if draw < new + shared {
            if draw >= new {
            if key == until {
            if one < other {
            items.next()
            items.next_back()
            let (key, value) = (key_of(number), value_of(step));
            let (mut map, mut other): (BTreeMap<_, _>, BTreeMap<_, _>) = (
            let (one, other) = (key_of(random.below(keys)), key_of(random.below(keys)));
            let (ours, theirs) = (Random(Cell::new(round)), Random(Cell::new(round)));
            let (start, step, len) = (
            let bound = |key: K| match random.below(3) {
            let count = ranges.iter().filter(|range| range.contains(&key)).count();
            let found = list.binary_search_by(|entry| entry.0.cmp(&key));
            let is_inside = range.contains(&key);
            let list = if is_inside && passes(key) {
            let lower = (0..ours).rev().map(|index| (2 * index, Box::new(false)));
            let mut list: Vec<_> = upper.clone().chain(lower.clone()).collect();
            let number = match round / 2 % 3 {
            let owned = |(key, value): (&K, &V)| (key.clone(), value.clone());
            let upper = (0..theirs).map(|index| (start + 2 * index, Box::new(true)));
            list.dedup_by_key(|entry| entry.0);
            list.push((
            list.push((key, value + is_inside as u64));
            list.retain(|(key, value)| {
            list.retain(|_| theirs.below(4) > 0);
            list.sort_by_key(|entry| entry.0);
            list[key as usize] += key + 1 + count as u64;
            map.append(&mut other);
            map.insert(random.below(len), 0);
            map.retain(|_, _| ours.below(4) > 0);
            match (found, round % 2 == 0, random.below(8)) {
            None => self.0.0.cmp(&other.0.0),
            passes(*key)
            random.below([20, 150, 2000][round % 3]),
            self.0
            set.extend(
            Some(lies) => lies.below(99).cmp(&49),
            }
            }
            }
            }
            }
            }
            }
            } else {
            });
            };
            };
            };
        ($walk:expr, $number:expr) => {
        (self.0.get() >> 33) % limit
        );
        );
        **entry.get_mut() += 1;
        *list[index].1 += 1;
        *value = key.get();
        .flat_map(|ours| COUNTS.map(|theirs| (ours, theirs)))
        .into_iter()
        // It grows and shrinks in turn, by random keys and by runs up and down.
        against_a_list(keys, Box::new, Box::new);
        against_a_list(keys, |number| (number as u32 / 5, number as u32), |_| ());
        against_a_list(keys, |number| format!("{number:05}"), |number| number as u8);
        against_a_list(keys, |number| number as u16, |number| [number; 5]);
        against_a_list(keys, |number| number, |number| [number; 20]);
        against_a_list(keys, |number| number, |number| [number; 9]);
        as_a_window::<1>(len);
        as_a_window::<20>(len);
        as_a_window::<9>(len);
        assert!((0..count).all(|key| map.remove(&key) == Some(value.clone())) && map.is_empty());
        assert!((changed == map) == is_same);
        assert!((entry.key(), entry.get()) == (&list[index].0, &list[index].1));
        assert!(changed == map);
        assert!(left.difference(&right).eq(those(|one, other| one && !other)));
        assert!(left.intersection(&right).eq(those(|one, other| one && other)));
        assert!(left.is_disjoint(&right) == (&left & &right).is_empty());
        assert!(left.is_subset(&(&left | &right)));
        assert!(left.is_subset(&right) == (&left - &right).is_empty());
        assert!(left.symmetric_difference(&right).eq(those(|one, other| one != other)));
        assert!(left.union(&right).eq(those(|one, other| one || other)));
        assert!(left.union(&right).min() == those(|one, other| one || other).next());
        assert!(list.into_iter().all(|entry| map.remove_entry(&entry.0) == Some(entry)));
        assert!(log.borrow().len() == key.0.0 as usize);
        assert!(map.extract_if(range, test).eq(taken));
        assert!(map.insert(new, [new; WORDS]).is_none());
        assert!(map.keys().copied().eq(0..count));
        assert!(map.len() == kept.len() && map.clone().into_iter().eq(kept));
        assert!(map.len() == list.len() && zigzag(map.clone().into_iter(), random) == list);
        assert!(map.remove(&old) == Some([old; WORDS]));
        assert!(map.values().eq(list.iter()));
        assert!(other.is_empty() && map.len() == list.len());
        assert!(replaced.replace(key).map(std::ptr::from_ref) == earlier.map(std::ptr::from_ref));
        extracts_from_ranges(len + 1);
        extremes_compare_nothing(len as u32);
        false
        for (&key, &value) in &map {
        for (key, value) in zigzag(map.iter_mut(), random) {
        for _ in 0..8 {
        for _ in 0..len / 2 + 1 {
        for _ in 0..random.below(4) {
        for key in 0..count {
        for key in 0..len {
        for range in ranges {
        for start in [2 * ours, 2 * ours.saturating_sub(1), ours, 1] {
        for step in 0..keys / 2 {
        holds_entries(len);
        if is_front {
        if round % 5 == 4 {
        lends_each_value_once(len);
        let (count, longest) = (
        let (index, mut entry) = match random.below(4) {
        let (key, value) = list[any].clone();
        let (left, right) = (any_set(), any_set());
        let (low, high) = (Included(one.min(other)), Excluded(one.max(other)));
        let (mut changed, key, value) = (map.clone(), key_of(random.below(keys)), value_of(0));
        let (mut map, mut other, mut list) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
        let (mut taken, mut kept) = (Vec::new(), Vec::new());
        let (mut until, mut draw) = (0, 0);
        let (new, shared) = (random.below(9), random.below(4));
        let (one, other) = (random.below(len + 1), random.below(len + 1));
        let any = random.below(list.len() as u64) as usize;
        let bound = || match random.below(5) {
        let earlier = keys[..index].iter().rfind(|other| *other == key);
        let is_front = random.below(4) < bias;
        let is_same = changed.insert(key, value.clone()) == Some(value);
        let mut set = BTreeSet::new();
        let mut upper = map.split_off(&key_of(random.below(keys)));
        let mut upper = map.split_off(&probe);
        let number = step * 997 % COUNT * 2;
        let passes = |key: u64| key * key % 11 < round % 12;
        let places: Vec<_> = all
        let range = (bound(), bound());
        let ranges = [(low, high), (low, Unbounded), (Unbounded, high)];
        let Some(item) = (if is_front {
        let start = random.below(keys);
        let test = |key: &u64, value: &mut u64| {
        let those = |keeps: fn(bool, bool) -> bool| places
        Loud(self.0, self.1)
        map.append(&mut other);
        map.append(&mut upper);
        map.append(&mut upper);
        map.extend((0..count).rev().map(|key| (key, value.clone())));
        map.extract_if(probe.clone()..probe.clone(), |_, _| lies.below(50) == 0)
        map.insert(Key(Loud(number, log), lies), Loud(number + 1, log));
        map.insert(number * 7919 % len, 0);
        map.range_mut(probe.clone()..).next_back();
        map.remove(&probe);
        match random.below(3) {
        match self.1 {
        scope.spawn(move || assert!(entry.key().get() + entry.remove() == 3));
        scope.spawn(move || rest.for_each(|(key, value)| *value = key.get()));
        self.0.cmp(&other.0)
        self.0.set(
        self.1.borrow_mut().push(self.0);
        self.1.borrow_mut().push(self.0);
        self.1.set(self.1.get() + 1);
        self.cmp(other).is_eq()
        set
        Some(self.cmp(other))
        unreachable!()
        upper.extend(list.iter().step_by(7).cloned());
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
        } else {
        }) else {
        };
        };
        };
        };
        };
    against_a_list(9000, |number| number as u32, |number| number);
    appends_stretches::<1>();
    appends_stretches::<9>();
    assert!(BTreeMap::from([((), ())]).iter_mut().count() == 1);
    assert!(built == replaced);
    assert!(built.iter().zip(&replaced).all(|(one, other)| std::ptr::eq(*one, *other)));
    assert!(count.get() == 0);
    assert!(dropped.into_iter().eq(0..2 * COUNT));
    assert!(map.first_entry().is_none() && map.last_entry().is_none());
    assert!(map.into_iter().eq((0..len).map(|key| (key, [key; WORDS]))));
    assert!(map.into_values().eq(0..500));
    assert!(map.is_empty());
    check();
    check();
    check();
    check();
    check();
    collects_and_appends();
    combines_sets(Box::new);
    combines_sets(|number| number);
    const COUNTS: [u32; 11] = [0, 1, 14, 16, 49, 63, 64, 127, 129, 700, 4200];
    count.set(0);
    drop(copy);
    drop(entries);
    drop(last);
    drop(map);
    dropped.sort();
    each_is_dropped_once_despite_lies();
    emptied.pop_first();
    entries.nth(100);
    fn below(&self, limit: u64) -> u64 {
    fn clone(&self) -> Self {
    fn cmp(&self, other: &Self) -> Ordering {
    fn cmp(&self, other: &Self) -> Ordering {
    fn drop(&mut self) {
    fn eq(&self, other: &Self) -> bool {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    for (index, key) in keys.iter().enumerate() {
    for (old, new) in up.chain(down) {
    for (ours, theirs) in COUNTS
    for _ in 0..100 {
    for _ in 0..12 {
    for _ in 0..50 {
    for keys in [6, 40, 500] {
    for len in 1..70 {
    for len in [0, 1, 63, 64, 300, 9000] {
    for len in [1, 63, 64, 5000] {
    for mut map in [BTreeMap::new(), emptied.clone(), emptied, rest, [].into()] {
    for number in 0..len {
    for round in 0..24 {
    for round in 0..300 {
    for round in 0..60 {
    for step in 0..COUNT {
    front
    front.extend(back.into_iter().rev());
    has_ends!(map.clone().into_iter(), |(key, _)| key.0);
    has_ends!(map.clone().into_keys(), |key| key.0);
    has_ends!(map.iter(), |(key, _)| key.0);
    has_ends!(map.iter_mut(), |(key, _)| key.0);
    has_ends!(map.keys(), |key| key.0);
    has_ends!(map.range(..), |(key, _)| key.0);
    has_ends!(map.range_mut(..), |(key, _)| key.0);
    has_ends!(set.clone().into_iter(), |key| key.0);
    has_ends!(set.iter(), |key| key.0);
    has_ends!(set.range(..), |key| key.0);
    in_the_order_of_the_keys();
    keeps_the_last_of_equal_keys::<0>();
    keeps_the_last_of_equal_keys::<300>();
    keeps_the_last_of_equal_keys::<5>();
    keeps_the_last_of_equal_keys::<63>();
    key_of: fn(u64) -> K,
    keys: u64,
    lends_to_another_thread();
    let (key, value) = rest.next().unwrap();
    let (log, lies) = (&RefCell::new(Vec::new()), &Random(Cell::new(1)));
    let (mut front, mut back, bias) = (Vec::new(), Vec::new(), random.below(5));
    let (mut map, mut list) = (BTreeMap::new(), Vec::<(K, V)>::new());
    let all: Vec<K> = (0..3000).map(key_of).collect();
    let any_set = || {
    let built = BTreeSet::from(std::array::from_fn::<_, N, _>(|index| &keys[index]));
    let check = || assert!(log.take().into_iter().eq(0..2 * COUNT));
    let copy = map.clone();
    let count = Cell::new(0);
    let down = (0..80).rev().map(|low| (low + len, low));
    let Entry::Occupied(entry) = map.entry(Cell::new(1)) else {
    let keys: [u64; N] = std::array::from_fn(|_| random.below(N as u64));
    let last = entries.next_back();
    let log = &RefCell::new(Vec::new());
    let mut dropped = log.take();
    let mut emptied = BTreeMap::from([(0, value.clone())]);
    let mut entries = loud(log, None).into_iter();
    let mut list = vec![0; len as usize];
    let mut list: Vec<_> = (0..len).map(|key| (key, Box::new(key))).collect();
    let mut map = BTreeMap::from([(Cell::new(1), 2)]);
    let mut map = BTreeMap::new();
    let mut map = BTreeMap::new();
    let mut map = BTreeMap::new();
    let mut map = BTreeMap::new();
    let mut map = loud(log, None);
    let mut map = loud(log, Some(lies));
    let mut map: BTreeMap<_, _> = (0..500u32).map(|key| (Cell::new(key), 1)).collect();
    let mut map: BTreeMap<_, _> = list.iter().cloned().collect();
    let mut map: BTreeMap<_, _> = set.iter().map(|key| (key.clone(), len - key.0)).collect();
    let mut replaced = BTreeSet::new();
    let mut rest = map.iter_mut();
    let probe = Key(Loud(0, &unheard), Some(lies));
    let random = &Random(Cell::new(1));
    let random = &Random(Cell::new(2));
    let random = &Random(Cell::new(keys));
    let random = &Random(Cell::new(len));
    let random = &Random(Cell::new(len));
    let random = Random(Cell::new(7));
    let random = Random(Cell::new(len));
    let random = Random(Cell::new(N as u64));
    let rest = emptied.split_off(&1);
    let set: BTreeSet<_> = (0..len).map(|number| Tallied(number, &count)).collect();
    let unheard = RefCell::new(Vec::new());
    let up = (0..80).map(|low| (low, low + len));
    loop {
    loud(log, None).retain(|key, _| {
    macro_rules! has_ends {
    map
    map.clear();
    map.extend((0..len).map(|key| (key, [key; WORDS])));
    sends_an_entry_whose_key_is_not_sync();
    starts_empty(5000, ());
    starts_empty(70, [7u64; 200]);
    std::thread::scope(|scope| {
    std::thread::scope(|scope| {
    value_of: fn(u64) -> V,
    while !list.is_empty() {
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
    });
    });
    });
    };
    };
#[derive(Clone)]
#[derive(Clone, PartialEq, Eq, PartialOrd)]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `BTreeMap` against a sorted list, and the order in which it drops and clones its entries.
/// A key that counts its comparisons.
/// Collects two maps and appends one, whose keys start anywhere up to the other's end. Then it takes the result apart.
/// Deals stretches of keys to one map, another or both, and appends the second.
/// Each entry in the range is tested once and in order, however the tree is rebalanced. Some ranges are backward.
/// Each way to an empty map leaves one that can gain levels and lose them again, whether or not it has a block.
/// Each way to get an occupied entry, and then each thing to do with it.
/// Equal keys are told apart by their addresses.
/// Every item is held before any is written.
/// It logs its number when it is cloned or dropped.
/// Takes each item from a random end.
/// The keys aren't `Sync`, and this thread keeps an entry of the leaf where the other starts.
/// The keys slide up and then back down, so the node's room moves from end to end.
/// The sets are made of stretches, so that whole leaves of one fall between keys of the other.
/// With a source of lies, it compares at random.
const COUNT: u32 = 5003;
fn against_a_list<K: Ord + Clone, V: PartialEq + Clone>(
fn appends_stretches<const WORDS: usize>() {
fn as_a_window<const WORDS: usize>(len: u64) {
fn collects_and_appends() {
fn combines_sets<K: Ord + Clone>(key_of: impl Fn(u64) -> K) {
fn each_is_dropped_once_despite_lies() {
fn extracts_from_ranges(len: u64) {
fn extremes_compare_nothing(len: u32) {
fn holds_entries(len: u64) {
fn in_the_order_of_the_keys() {
fn keeps_the_last_of_equal_keys<const N: usize>() {
fn lends_each_value_once(len: u64) {
fn lends_to_another_thread() {
fn loud<'a>(log: &'a RefCell<Vec<u32>>, lies: Option<&'a Random>) -> BTreeMap<Key<'a>, Loud<'a>> {
fn main() {
fn sends_an_entry_whose_key_is_not_sync() {
fn starts_empty<V: Clone + PartialEq>(count: u32, value: V) {
fn zigzag<T>(mut items: impl DoubleEndedIterator<Item = T>, random: &Random) -> Vec<T> {
impl Clone for Loud<'_> {
impl Drop for Loud<'_> {
impl Eq for Key<'_> {}
impl Ord for Key<'_> {
impl Ord for Tallied<'_> {
impl PartialEq for Key<'_> {
impl PartialOrd for Key<'_> {
impl Random {
struct Key<'a>(Loud<'a>, Option<&'a Random>);
struct Loud<'a>(u32, &'a RefCell<Vec<u32>>);
struct Random(Cell<u64>);
struct Tallied<'a>(u32, &'a Cell<usize>);
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::ops::RangeBounds;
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
