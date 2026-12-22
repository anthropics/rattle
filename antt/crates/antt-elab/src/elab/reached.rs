























                        "{name}, {every}"
                        members.contains(&name),
                        reached.contains(name),
                    "{every}"
                    "{every}"
                    );
                    assert_eq!(
                    matches!(numbers, Numbers::Few(_)),
                    members,
                    members.len() <= 10,
                    one_by_one.one(heads.number(name).expect("numbered"));
                    reached.sorted().iter().collect::<Vec<_>>(),
                (bits.get(n as usize / 64)).is_some_and(|w| w & (1 << (n % 64)) != 0)
                (self.bits().iter_mut().zip(theirs.iter())).for_each(|(w, t)| *w |= t)
                );
                );
                .for_each(|n| heads.add(n));
                .skip(usize::from(late))
                // (the union of a set with itself and with one of its members)
                // (thrice, so that a small set too outgrows the list: at 40; at 150 it does not)
                assert!(!reached.contains("nobody"));
                assert_eq!(
                assert_eq!(
                for name in &all {
                for name in members.iter().rev().chain(&members).chain(&members) {
                let members: Vec<&String> = all.iter().step_by(every).collect();
                let mut one_by_one = Gathering::over(&heads);
                let mut union = Gathering::over(&heads);
                let numbers = one_by_one.done();
                let reached = Reached::new(Arc::clone(&heads), union.done());
                return Numbers::Few(self.list.into());
                union.all(&numbers);
                union.all(&numbers);
                union.one(heads.number(members[0]).expect("numbered"));
                }
                }
            (0..15).for_each(|n| long.one(n));
            .insert(head.to_string(), self.names.len() as u32);
            .is_none_or(|last| self.in_order && last.as_str() < head);
            .last()
            .map(move |left| at as u32 * 64 + left.trailing_zeros())
            .names
            .take_while(|left| *left != 0)
            // (a list that never outgrew itself, and yet is longer than the bits)
            all.iter()
            assert!(matches!(long.done(), Numbers::Many(_)));
            assert_eq!(heads.in_order, !late);
            bits: None,
            false => Numbers::Many(bits.into()),
            for every in [1, 2, 7, 40, 150] {
            heads.add(&all[0]);
            if self.list.len() <= 2 * self.words {
            let heads = Arc::new(heads);
            let mut heads = Heads::default();
            let mut long = Gathering::over(&heads);
            list: Vec::new(),
            names.sort();
            Numbers::Few(list) => list.binary_search(&n).is_ok(),
            Numbers::Few(list) => list.iter().for_each(|&n| self.one(n)),
            Numbers::Few(list) => list.iter().map(|&n| name(n)).collect(),
            Numbers::Many(bits) => members_of(bits).map(name).collect(),
            Numbers::Many(bits) => {
            Numbers::Many(theirs) => {
            return;
            self.bits();
            self.list.dedup();
            self.list.sort_unstable();
            true => Numbers::Few(members_of(bits).collect()),
            words: heads.len().div_ceil(64),
            }
            }
            }
            }
        (self.heads.number(name)).is_some_and(|n| self.numbers.holds(n))
        // (four bytes a member against eight a word)
        bits
        f.debug_set().entries(self.sorted()).finish()
        for late in [false, true] {
        Gathering {
        if !self.heads.in_order {
        if self.bits.is_none() {
        if self.bits.is_some() || self.list.len() > 4 * self.words {
        if self.numbers.contains_key(head) {
        let all: Vec<String> = (0..300).map(|k| format!("l{k:03}")).collect();
        let bits = self.bits.get_or_insert_with(|| vec![0; self.words]);
        let members: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
        let mut names: Vec<String> = match &self.numbers {
        let name = |n: u32| self.heads.names[n as usize].clone();
        match members <= 2 * bits.len() {
        match self {
        match set {
        names
        Numbers::of(self.bits())
        Reached { heads, numbers }
        self.in_order = self
        self.list.drain(..).for_each(|n| mark(bits, n));
        self.list.push(n);
        self.names.len()
        self.names.push(head.to_string());
        self.numbers
        self.numbers.get(head).copied()
        std::iter::successors(Some(word), |left| Some(left & left.wrapping_sub(1)))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
    #[test]
    (bits.iter().enumerate()).flat_map(|(at, &word)| {
    /// A set says the same in either form, whether its names were numbered in order or came late.
    /// bit `n % 64` of word `n / 64` for the number `n`; a number past the end is not in the set
    /// Gives `head` the next number, if it has none.
    /// how many words hold a bit for every number
    /// in rising order
    /// The bits, with what the list held put into them.
    /// The names, sorted.
    /// The set that `bits` holds, laid out as in [`Numbers::Many`], in whichever form is smaller.
    /// whether a greater number has a greater name, as it has until a name comes late
    bits: Option<Vec<u64>>,
    bits[n as usize / 64] |= 1 << (n % 64);
    Few(Arc<[u32]>),
    fn a_set_of_numbers_says_what_a_set_of_names_says() {
    fn bits(&mut self) -> &mut [u64] {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn holds(&self, n: u32) -> bool {
    fn of(bits: &[u64]) -> Numbers {
    heads: Arc<Heads>,
    in_order: bool,
    list: Vec<u32>,
    Many(Arc<[u64]>),
    names: Vec<String>,
    numbers: Numbers,
    numbers: TextMap<String, u32>,
    pub fn contains(&self, name: &str) -> bool {
    pub(crate) fn add(&mut self, head: &str) {
    pub(crate) fn all(&mut self, set: &Numbers) {
    pub(crate) fn done(mut self) -> Numbers {
    pub(crate) fn len(&self) -> usize {
    pub(crate) fn new(heads: Arc<Heads>, numbers: Numbers) -> Reached {
    pub(crate) fn number(&self, head: &str) -> Option<u32> {
    pub(crate) fn one(&mut self, n: u32) {
    pub(crate) fn over(heads: &Heads) -> Gathering {
    pub(crate) fn sorted(&self) -> Vec<String> {
    use super::*;
    words: usize,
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
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! list of numbers, or one bit for each number, whichever is smaller ([`Numbers`]).
//! So the first segments are numbered once for the session ([`Heads`]), and a module's set is a
//! that this one reaches ([`super::Table::module_named`]). Every module of a session has such a set. As sets of strings
//! they cost the square of the number of libraries along a chain of them, in time and in memory.
//! Which libraries a module reaches, kept as numbers.
//! While a module is checked the session asks whether a qualifier of its header is spelled as a module is named: like the first segment of the name of some module
/// A set of [`Heads`]' numbers.
/// A set of numbers in the making: the union of what is put in. It is a list while that is short, so that a module with a
/// few small imports costs nothing that grows with the number of [`Heads`].
/// Puts the number `n` into `bits`, which has room for it.
/// The first segments of a session's modules' names, each with its number.
/// The numbers whose bits are set, rising. (An empty word costs one look.)
/// What the display takes for a module's name while one module is checked ([`super::Shared::reach`]).
fn mark(bits: &mut [u64], n: u32) {
fn members_of(bits: &[u64]) -> impl Iterator<Item = u32> + '_ {
impl Gathering {
impl Heads {
impl Numbers {
impl Reached {
impl std::fmt::Debug for Reached {
mod tests {
pub struct Reached {
pub(crate) enum Numbers {
pub(crate) struct Gathering {
pub(crate) struct Heads {
use crate::hash::TextMap;
use std::sync::Arc;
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
