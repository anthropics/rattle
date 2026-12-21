





















                        self.awake.insert(self.keys[i], is_cached);
                    && let Some(is_cached) = self.left.remove(&old)
                    (sleep.into_iter()).for_each(|k| it.sleeps(k, *waits(k).expect("it waits")));
                    assert!(it.in_order(cached).eq(anew.in_order(cached)));
                    assert_eq!(it.awake(cached).find(can), anew.in_order(cached).find(can));
                    edges[k].push(draw(k));
                    if self.awake.remove(&old).is_some() {
                    it.has_more_imports((k, &place), |k| edges[k].iter().copied(), work);
                    it.is_taken(k);
                    left.retain(|&j| j != k);
                    let can = |k: &usize| waits(*k).is_none();
                    let sleep = Vec::from_iter(it.awake(cached).take_while(|k| !can(k)));
                    self.keys[i].0 = Reverse(chain);
                    self.left.insert(self.keys[i], is_cached);
                    todo.push((place[i], i));
                    }
                .collect(),
                .map(|&k| keys[k])
                assert_eq!(it.work_left(), anew.work_left());
                edges[n - 1].push(0);
                for cached in [false, true] {
                if chain > old.0.0
                if k > 0 && draw(2) == 0 {
                it.has_entered(0, 0, work(0));
                it.has_more_imports((n - 1, &place), |k| edges[k].iter().copied(), work);
                left.insert(0, 0);
                let (old, chain) = (self.keys[i], self.keys[j].0.0 + work(i).unwrap_or(0) + 1);
                let anew = ToCome::new((&left, n), |k| edges[k].iter().copied(), work);
                let k = left[draw(left.len())];
                let waits = |k: usize| edges[k].iter().find(|i| left.contains(i));
                self.awake.insert(key, self.left.cached.contains(&key));
                todo.pop();
                Vec::from_iter((0..n).map(|k| Vec::from_iter(k.checked_sub(1 + draw(3)))));
                {
                }
                }
                }
                } else if edges[k].iter().all(|i| !left.contains(i)) {
            &self.all
            &self.cached
            (edges.iter_mut()).for_each(|it| it.retain(|&i| i >= late));
            (seed >> 33) as usize % below
            all: order.iter().map(|&k| keys[k]).collect(),
            asleep: Default::default(),
            awake: lists(),
            cached: (order.iter().filter(|&&k| work(k).is_none()))
            each[k] = work(k).unwrap_or(0);
            for i in imports(j) {
            if late == 1 {
            if self.left.all.contains(&key) {
            imports(k).for_each(|i| above[i] = above[i].max(chain));
            keys,
            keys[k] = (Reverse(chain), at as u32, k as u32);
            left: lists(),
            let (n, late) = (2 + draw(20), draw(2));
            let chain = above[k] + each[k] + 1;
            let key = self.keys[k];
            let mut edges =
            let mut it = ToCome::new((&left, n), |k| edges[k].iter().copied(), work);
            let mut left = Vec::from_iter(late..n);
            let place = Vec::from_iter(0..n);
            let weights = Vec::from_iter((0..n).map(|_| Some(draw(4)).filter(|it| *it > 0)));
            let work = |k: usize| weights[k];
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            self.awake.remove(key);
            self.left.remove(key);
            while !left.is_empty() {
            while todo.peek().is_some_and(|again| again.1 == j) {
            work: (each.clone(), each.iter().sum()),
            }
            }
            }
            }
            }
        &mut self,
        &self,
        (k, place): (usize, &[usize]),
        (order, modules): (&[usize], usize),
        // (importers first, so that a module's chain is final when it is passed on)
        cached_alone: bool,
        for (at, &k) in order.iter().enumerate().rev() {
        for _ in 0..200 {
        for k in self.asleep.remove(&it).unwrap_or_default() {
        if cached_alone {
        if let Some(key) = self.keys.get(k) {
        imports: impl Fn(usize) -> I,
        imports: impl Fn(usize) -> I,
        k: usize,
        let (key, is_cached) = ((Reverse(0), place as u32, k as u32), work.is_none());
        let (mut keys, mut above) = (vec![Key::default(); modules], vec![0; modules]);
        let after = after.map(|key| key.2 as usize);
        let after = self.left.of(cached_alone).range(self.keys[k]..);
        let lists = || Lists {
        let mut draw = |below: usize| {
        let mut each = vec![0; modules];
        let mut seed = 7u64;
        let mut todo = BinaryHeap::from([(place[k], k)]);
        self.all.insert(key);
        self.all.remove(key).then(|| self.cached.remove(key))
        self.asleep.entry(until).or_default().push(k);
        self.awake.insert(key, is_cached);
        self.awake.of(cached_alone).iter().map(|key| key.2 as usize)
        self.awake.remove(&self.keys[k]);
        self.cached.extend(is_cached.then_some(key));
        self.keys.get(k).map_or(0, |key| key.0.0)
        self.keys.resize(self.keys.len().max(k + 1), Key::default());
        self.keys[k] = key;
        self.left.all.first().map_or(0, |key| key.0.0)
        self.left.insert(key, is_cached);
        self.left.of(cached_alone).iter().map(|key| key.2 as usize)
        self.wakes_those_over(k);
        self.work.0.resize(self.keys.len(), 0);
        self.work.0[k] = work.unwrap_or(0);
        self.work.1
        self.work.1 += self.work.0[k];
        self.work.1 -= self.work.0.get_mut(k).map_or(0, std::mem::take);
        std::iter::once(k).chain(after.filter(move |it| *it != k))
        ToCome {
        while let Some((_, j)) = todo.pop() {
        work: impl Fn(usize) -> Option<usize>,
        work: impl Fn(usize) -> Option<usize>,
        }
        }
        }
        }
        }
        }
        }
        } else {
        };
        };
    #[test]
    ) -> impl Iterator<Item = usize> {
    ) -> ToCome {
    ) {
    /// [`ToCome::in_order`] without those that sleep.
    /// `it` is made or taken, or some module imports it no longer.
    /// `k` cannot begin while its import `until` is neither made nor taken.
    /// `k`, and what comes after it in [`ToCome::in_order`].
    /// `order`: dependencies first. `work`: what elaborating a module weighs; `None` if it is not to be elaborated.
    /// by module
    /// Over drawn graphs in which edges come and modules are taken, the modules stand as in a list that is made anew after each step: by the heaviest chain above
    /// The chains through `k` go on below its new imports. `place`: each module's place in an order that has dependencies first.
    /// The module `k` has entered the graph late. It comes last until [`ToCome::has_more_imports`] finds it under a chain.
    /// the others, by the import that each waits for
    /// The weight of the heaviest chain from `k` up.
    /// them, and then by their places. And the first that can begin is awake.
    /// those of `left` that do not sleep
    /// those that are not to be elaborated
    /// what each module that is left weighs, and their sum
    /// Whether it is cached, if it was here.
    all: BTreeSet<Key>,
    asleep: crate::hash::Map<usize, Vec<usize>>,
    awake: Lists,
    cached: BTreeSet<Key>,
    fn insert(&mut self, key: Key, is_cached: bool) {
    fn of(&self, cached_alone: bool) -> &BTreeSet<Key> {
    fn remove(&mut self, key: &Key) -> Option<bool> {
    fn the_order_is_that_of_a_list_made_anew() {
    keys: Vec<Key>,
    left: Lists,
    pub(super) fn awake(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
    pub(super) fn beginning_with(
    pub(super) fn chain(&self, k: usize) -> usize {
    pub(super) fn has_entered(&mut self, k: usize, place: usize, work: Option<usize>) {
    pub(super) fn has_more_imports<I: Iterator<Item = usize>>(
    pub(super) fn heaviest_chain(&self) -> usize {
    pub(super) fn in_order(&self, cached_alone: bool) -> impl Iterator<Item = usize> {
    pub(super) fn is_taken(&mut self, k: usize) {
    pub(super) fn new<I: Iterator<Item = usize>>(
    pub(super) fn sleeps(&mut self, k: usize, until: usize) {
    pub(super) fn wakes_those_over(&mut self, it: usize) {
    pub(super) fn work_left(&self) -> usize {
    use super::ToCome;
    work: (Vec<usize>, usize),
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
#[cfg(test)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The modules that a check on threads has still to begin, in the order in which it begins them: those under the longest chains of importers first.
/// The weight of the heaviest chain from a module up; a number that follows the graph's order as it was when the module came here; and the module.
impl Lists {
impl ToCome {
mod tests {
pub(super) struct ToCome {
struct Lists {
type Key = (Reverse<usize>, u32, u32);
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};
}
}
}
}
}
