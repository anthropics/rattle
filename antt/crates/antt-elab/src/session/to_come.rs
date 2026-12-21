// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The modules that a check on threads has still to begin, in the order in which it begins them: those under the longest chains of importers first.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

/// The weight of the heaviest chain from a module up; a number that follows the graph's order as it was when the module came here; and the module.
type Key = (Reverse<usize>, u32, u32);

#[derive(Default)]
struct Lists {
    all: BTreeSet<Key>,
    /// those that are not to be elaborated
    cached: BTreeSet<Key>,
}

impl Lists {
    fn of(&self, cached_alone: bool) -> &BTreeSet<Key> {
        if cached_alone {
            &self.cached
        } else {
            &self.all
        }
    }

    fn insert(&mut self, key: Key, is_cached: bool) {
        self.all.insert(key);
        self.cached.extend(is_cached.then_some(key));
    }

    /// Whether it is cached, if it was here.
    fn remove(&mut self, key: &Key) -> Option<bool> {
        self.all.remove(key).then(|| self.cached.remove(key))
    }
}

#[derive(Default)]
pub(super) struct ToCome {
    /// by module
    keys: Vec<Key>,
    /// what each module that is left weighs, and their sum
    work: (Vec<usize>, usize),
    left: Lists,
    /// those of `left` that do not sleep
    awake: Lists,
    /// the others, by the import that each waits for
    asleep: crate::hash::Map<usize, Vec<usize>>,
}

impl ToCome {
    /// `order`: dependencies first. `work`: what elaborating a module weighs; `None` if it is not to be elaborated.
    pub(super) fn new<I: Iterator<Item = usize>>(
        (order, modules): (&[usize], usize),
        imports: impl Fn(usize) -> I,
        work: impl Fn(usize) -> Option<usize>,
    ) -> ToCome {
        let (mut keys, mut above) = (vec![Key::default(); modules], vec![0; modules]);
        let mut each = vec![0; modules];
        for (at, &k) in order.iter().enumerate().rev() {
            each[k] = work(k).unwrap_or(0);
            let chain = above[k] + each[k] + 1;
            keys[k] = (Reverse(chain), at as u32, k as u32);
            imports(k).for_each(|i| above[i] = above[i].max(chain));
        }
        let lists = || Lists {
            all: order.iter().map(|&k| keys[k]).collect(),
            cached: (order.iter().filter(|&&k| work(k).is_none()))
                .map(|&k| keys[k])
                .collect(),
        };
        ToCome {
            left: lists(),
            awake: lists(),
            asleep: Default::default(),
            work: (each.clone(), each.iter().sum()),
            keys,
        }
    }

    pub(super) fn in_order(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
        self.left.of(cached_alone).iter().map(|key| key.2 as usize)
    }

    /// [`ToCome::in_order`] without those that sleep.
    pub(super) fn awake(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
        self.awake.of(cached_alone).iter().map(|key| key.2 as usize)
    }

    /// `k` cannot begin while its import `until` is neither made nor taken.
    pub(super) fn sleeps(&mut self, k: usize, until: usize) {
        self.awake.remove(&self.keys[k]);
        self.asleep.entry(until).or_default().push(k);
    }

    /// `it` is made or taken, or some module imports it no longer.
    pub(super) fn wakes_those_over(&mut self, it: usize) {
        for k in self.asleep.remove(&it).unwrap_or_default() {
            let key = self.keys[k];
            if self.left.all.contains(&key) {
                self.awake.insert(key, self.left.cached.contains(&key));
            }
        }
    }

    /// `k`, and what comes after it in [`ToCome::in_order`].
    pub(super) fn beginning_with(
        &self,
        k: usize,
        cached_alone: bool,
    ) -> impl Iterator<Item = usize> {
        let after = self.left.of(cached_alone).range(self.keys[k]..);
        let after = after.map(|key| key.2 as usize);
        std::iter::once(k).chain(after.filter(move |it| *it != k))
    }

