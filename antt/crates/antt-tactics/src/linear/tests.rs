// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

fn int(text: &str) -> Int {
    let (neg, digits) = text
        .strip_prefix('-')
        .map_or((false, text), |it| (true, it));
    let wide = num_bigint::BigUint::parse_bytes(digits.as_bytes(), 10).expect("digits");
    Int::from_le_bytes(neg, &wide.to_bytes_le())
}

/// Rows as in `>= 5 3:0 -2:1; = 0 1:2`: the constant, then each coefficient with its variable.
fn rows(text: &str) -> Vec<Constraint> {
    let row = |it: &str| {
        let mut words = it.split_whitespace();
        let eq = words.next().expect("a sign") == "=";
        let c = int(words.next().expect("a constant"));
        let term = |it: &str| {
            let (k, x) = it.split_once(':').expect("k:x");
            (x.parse().expect("a variable"), int(k))
        };
        let mut a = Vec::from_iter(words.map(term));
        a.sort_by_key(|it: &(usize, Int)| it.0);
        Constraint { c, a, eq }
    };
    text.split(';')
        .filter(|it| !it.trim().is_empty())
        .map(row)
        .collect()
}

fn vars(all: &[Constraint]) -> usize {
    let named = all.iter().flat_map(|it| &it.a);
    named.map(|it| it.0 + 1).max().unwrap_or(0)
}

fn holds(row: &Constraint, at: &[Int]) -> bool {
    let sum = (row.a.iter()).fold(row.c.clone(), |sum, (x, k)| &sum + &(k * &at[*x]));
    sum.is_zero() || !row.eq && sum.is_pos()
}

/// Claims, terms of clashes, the bits of the longest factor; it panics unless the refutation is one.
fn size(all: &[Constraint], it: &Refutation) -> [usize; 3] {
    assert_eq!(it.given, all.len());
    let (mut facts, mut size) = (all.to_vec(), [0; 3]);
    // (a block, and how many of its claims are proved)
    let mut todo = vec![(0, 0)];
    let mut seen = vec![false; it.blocks.len()];
    while let Some((b, done)) = todo.pop() {
        let block = &it.blocks[b];
        if done == 0 {
            assert!(
                !std::mem::replace(&mut seen[b], true),
                "a block is used once"
            );
        } else {
            *facts.last_mut().expect("the denial") = block.claims[done - 1].0.clone();
        }
        if let Some((claim, inner)) = block.claims.get(done) {
            assert!(!claim.eq && claim.a.is_sorted_by(|a, b| a.0 < b.0));
            assert!(claim.a.iter().all(|it| !it.1.is_zero()));
            facts.push(Constraint {
                c: &-&claim.c - &Int::ONE,
                a: claim.a.iter().map(|(x, k)| (*x, -k)).collect(),
                eq: false,
            });
            todo.extend([(b, done + 1), (*inner, 0)]);
            size[0] += 1;
            continue;
        }
        let (mut c, mut sum) = (Int::ZERO, std::collections::BTreeMap::new());
        for (fact, k) in &block.clash {
            let fact = &facts[*fact];
            assert!(k.is_pos() || fact.eq && k.is_neg(), "a factor's sign");
            c = &c + &(k * &fact.c);
            for (x, its) in &fact.a {
                let had = sum.entry(*x).or_insert(Int::ZERO);
                *had = &*had + &(k * its);
            }
            size[2] = size[2].max(k.bits() as usize);
        }
        assert!(c.is_neg() && sum.values().all(|k| !k.is_pos()), "no clash");
        size[1] += block.clash.len();
        facts.truncate(facts.len() - block.claims.len());
    }
    assert!(seen.iter().all(|it| *it), "each block is used");
    size
}

/// The values, if there are any; the answer is checked. `None`: it stopped.
fn checked(all: &[Constraint], most: u64) -> Option<Option<Vec<Int>>> {
    let (answer, spent) = decide(all, vars(all), most);
    assert!(spent.long <= spent.steps);
    match answer {
        Answer::Refuted(it) => Some((size(all, &it), None).1),
        Answer::Values(at) => {
            assert!(at.len() == vars(all) && at.iter().all(|v| !v.is_neg()));
            assert!(all.iter().all(|row| holds(row, &at)), "values that fail");
            Some(Some(at))
        }
        Answer::Stopped => None,
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }

    fn within(&mut self, n: u64) -> Int {
        Int::from(i128::from(self.below(2 * n + 1)) - i128::from(n))
    }

    /// With or without an upper bound on each variable.
    fn system(&mut self, bound: Option<i128>) -> Vec<Constraint> {
        let (vars, wide) = (
            1 + self.below(4) as usize,
            [2, 5, 12, 60][self.below(4) as usize],
        );
        let mut all = Vec::new();
        for _ in 0..1 + self.below(5) {
            let a = (0..vars).map(|x| (x, self.within(wide)));
            let a = Vec::from_iter(a.filter(|it| !it.1.is_zero()));
            let (c, eq) = (self.within(3 * wide), self.below(4) == 0);
            if !eq && self.below(3) == 0 {
                let a = a.iter().map(|(x, k)| (*x, -k)).collect();
                let c = &Int::from(i128::from(self.below(wide))) - &c;
                all.push(Constraint { c, a, eq });
            }
            all.push(Constraint { c, a, eq });
        }
        let bounds = (0..vars).filter_map(|x| {
            let (c, a) = (Int::from(bound?), vec![(x, Int::from(-1))]);
            Some(Constraint { c, a, eq: false })
        });
        all.extend(bounds);
        all
    }
}

#[test]
fn random_systems_are_decided() {
    let mut random = Random(1);
    for round in 0..6000 {
        let all = random.system((round % 2 == 0).then_some(6));
        // (a refutation and values are each checked, so only a stop can be wrong)
        assert!(checked(&all, 2_000_000).is_some(), "{all:?}");
    }
}

#[test]
fn absurd_at_whole_numbers() {
    let (big, less) = (Int::pow2(1500), &Int::pow2(1500) - &Int::ONE);
    let field =
        format!("= 0 1:0 {big}:1 -{big}:2 -1:3; >= {less} -1:0; >= {less} -1:3; >= -1 1:3 -1:0");
    for text in [
        "= -1 2:0 -2:1",
        ">= -1 3:0 -3:1; >= 2 -3:0 3:1",
