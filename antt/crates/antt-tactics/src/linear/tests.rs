



















                    a,
                    c,
                    eq: random.below(4) > 0,
                !std::mem::replace(&mut seen[b], true),
                "a block is used once"
                &random.within(5) * &[Int::ONE, edge.clone()][usize::from(random.below(5) == 0)];
                *had = &*had + &(k * its);
                .count()
                .filter(|it| it.0 == x)
                .filter(|row| row.a.iter().any(|it| it.0 == x))
                .flat_map(|it| &it.a)
                .map(|it| it.1.bits())
                .max()
                [Int::ONE, &edge + &random.within(1)][usize::from(random.below(4) == 0)].clone();
                a: claim.a.iter().map(|(x, k)| (*x, -k)).collect(),
                all.push(Constraint { c, a, eq });
                all.push(Constraint { c, a, eq });
                c: &-&claim.c - &Int::ONE,
                Constraint {
                eq: false,
                let a = a.iter().map(|(x, k)| (*x, -k)).collect();
                let a = a.iter().map(|(x, k)| (*x, -k)).collect();
                let c = &(&wide * &random.within(1).abs()) + &(&random.within(3).abs() - &c);
                let c = &Int::from(i128::from(self.below(wide))) - &c;
                let had = sum.entry(*x).or_insert(Int::ZERO);
                random.below(all.len() as u64) as usize,
                },
            &format!(">= -1 1:0 -1:1; >= -3 1:1; >= -{large} 1:0"),
            &format!("{large} 3"),
            ((i + 1) % 40, ten(59, i)),
            ((i + 5) % 40, -ten(61, 31 * i)),
            (i, ten(60, 7919 * i)),
            (x.parse().expect("a variable"), int(k))
            );
            );
            *facts.last_mut().expect("the denial") = block.claims[done - 1].0.clone();
            .0
            .wrapping_add(1442695040888963407);
            .wrapping_mul(6364136223846793005)
            1 + self.below(4) as usize,
            [2, 5, 12, 60][self.below(4) as usize],
            a.truncate(1 + usize::from(x != y));
            all.insert(
            all.iter()
            all.iter()
            all.push(Constraint { c, a, eq });
            all.push(Constraint { c, a, eq });
            assert!(
            assert!(!claim.eq && claim.a.is_sorted_by(|a, b| a.0 < b.0));
            assert!(all.iter().all(|row| holds(row, &at)), "values that fail");
            assert!(at.len() == vars(all) && at.iter().all(|v| !v.is_neg()));
            assert!(claim.a.iter().all(|it| !it.1.is_zero()));
            assert!(k.is_pos() || fact.eq && k.is_neg(), "a factor's sign");
            assert!(less.is_none() || less == whole, "{all:?}");
            c = &c + &(k * &fact.c);
            continue;
            facts.push(Constraint {
            for (x, its) in &fact.a {
            if !eq && random.below(2) == 0 {
            if !eq && self.below(3) == 0 {
            Int::pow2([1, 62, 63, 126, 127][round % 5]),
            let (c, a) = (Int::from(bound?), vec![(x, Int::from(-1))]);
            let (c, eq) = (&k(0) * &Int::from(3), random.below(4) == 0);
            let (c, eq) = (self.within(3 * wide), self.below(4) == 0);
            let (k, x) = it.split_once(':').expect("k:x");
            let (x, y) = (random.below(n) as usize, random.below(n) as usize);
            let a = (0..vars).map(|x| (x, self.within(wide)));
            let a = Vec::from_iter((0..vars).map(|x| (x, k(x))).filter(|it| !it.1.is_zero()));
            let a = Vec::from_iter(a.filter(|it| !it.1.is_zero()));
            let c =
            let fact = &facts[*fact];
            let k =
            let less = checked(&all, random.below(most + 1)).map(|it| it.is_some());
            let mut a = vec![(x.min(y), Int::ONE), (x.max(y), -k)];
            let mut k = |_| &(&random.within(2) * &wide) + &random.within(4);
            size[0] += 1;
            size[2] = size[2].max(k.bits() as usize);
            Some(Constraint { c, a, eq: false })
            Some(Some(at))
            todo.extend([(b, done + 1), (*inner, 0)]);
            vars(&all) as u64 + 2,
            }
            }
            }
            });
        "= -1 2:0 -2:1",
        "= -29 6:0 10:1 15:2",
        "= 0 1:0 -2:1; = -1 1:0 -2:2",
        "= 1",
        ">= -1 3:0 -3:1; >= 2 -3:0 3:1",
        ">= -1",
        ">= -27 11:0 13:1 -24:2; >= 45 -11:0 -13:1 24:2; >= 10 7:0 -9:1 2:2; >= 4 -7:0 9:1 -2:2",
        ">= -27 11:0 13:1; >= 45 -11:0 -13:1; >= 10 7:0 -9:1; >= 4 -7:0 9:1",
        ">= 0 -1:0 1:1; >= -1 281474976710656:2 1:5 4294967296:6 -281474976710656:8 -1:11 -4294967296:12; = 0 -1:0 4398046511104:2 1:3; >= 4398046511103 -1:3; = 0 -1:0 1073741824:4 1:5; >= 1073741823 -1:5; = 0 -1:4 1:6 4096:7; >= 4095 -1:6; = 0 -1:1 4398046511104:8 1:9; >= 4398046511103 -1:9; = 0 -1:1 1073741824:10 1:11; >= 1073741823 -1:11; = 0 -1:10 1:12 4096:13; >= 4095 -1:12",
        &field,
        (
        ("= -8 7:0 5:1 -4:2", "1 1 1"),
        (">= -1 1:0 -1:1; >= 0 1:0 -1:1", "1 0"),
        (">= 5 -1:0; >= 0 1:0 -1:1; >= -2 1:2", "0 0 2"),
        (self.0 >> 33) % n
        ),
        );
        );
        .collect()
        .filter(|it| !it.trim().is_empty())
        .map(row)
        .map_or((false, text), |it| (true, it));
        .strip_prefix('-')
        // (a refutation and values are each checked, so only a stop can be wrong)
        ];
        a.sort_by_key(|it: &(usize, Int)| it.0);
        a.sort_by_key(|it| it.0);
        all
        all.extend(bounds);
        all.push(Constraint { c, a, eq: true });
        all_told += usize::from(first.is_some());
        Answer::Refuted(it) => Some((size(all, &it), None).1),
        Answer::Stopped => None,
        Answer::Values(at) => {
        assert!(c.is_neg() && sum.values().all(|k| !k.is_pos()), "no clash");
        assert!(checked(&all, 2_000_000).is_some(), "{all:?}");
        assert!(matches!(answer, Answer::Stopped) && spent.steps == most);
        assert_eq!(checked(&rows(text), 2_000), Some(None), "{text}");
        assert_eq!(found, Some(Some(values.clone())), "{text}");
        assert_eq!(found.is_some(), first.is_some());
        Constraint { c, a, eq }
        Constraint { c, a, eq }
        facts.truncate(facts.len() - block.claims.len());
        for (fact, k) in &block.clash {
        for _ in 0..1 + random.below(8) {
        for _ in 0..1 + self.below(5) {
        for _ in 0..3 {
        for _ in 0..random.below(4) {
        format!("= 0 1:0 {big}:1 -{big}:2 -1:3; >= {less} -1:0; >= {less} -1:3; >= -1 1:3 -1:0");
        if done == 0 {
        if let Some((claim, inner)) = block.claims.get(done) {
        Int::from(i128::from(self.below(2 * n + 1)) - i128::from(n))
        least += usize::from(first.is_some() && found == first);
        let (answer, spent) = decide(&all, 45, most);
        let (c, eq) = (Int::from(-1 - i as i128), true);
        let (mut c, mut sum) = (Int::ZERO, std::collections::BTreeMap::new());
        let (n, edge) = (
        let (vars, mut all) = (2 + random.below(7) as usize, Vec::new());
        let (vars, wide) = (
        let a = a.into_iter().filter(|it| it.1 != 0);
        let a = a.map(|(x, k)| (x, Int::from(k))).collect();
        let a = Vec::from_iter((0..45).map(|x| (x, random.below(100) as i128)));
        let all = random.system((round % 2 == 0).then_some(6));
        let all = random.system(Some(6));
        let block = &it.blocks[b];
        let bounds = (0..vars).filter_map(|x| {
        let c = int(words.next().expect("a constant"));
        let c = Int::from(-a.iter().map(|it| it.1).sum::<i128>() / 2);
        let eq = words.next().expect("a sign") == "=";
        let first = points.find(|at| all.iter().all(|row| holds(row, at)));
        let found = checked(&all, 200_000).expect("it is decided");
        let found = checked(&rows(text), 2_000);
        let longest = |x| {
        let most = decide(&all, vars(&all), 200_000).1.steps;
        let mut a = vec![
        let mut a = Vec::from_iter(words.map(term));
        let mut all = random.system((round % 3 == 0).then_some(9));
        let mut all = Vec::new();
        let mut order = Vec::from_iter(0..vars(&all));
        let mut points = (0..7u32.pow(vars(&all) as u32)).map(point);
        let mut words = it.split_whitespace();
        let named = |x| {
        let place = |x| order.iter().position(|it| *it == x).expect("a place") as u32;
        let point = |k: u32| (0..vars(&all)).map(move |x| k / 7u32.pow(place(x)) % 7);
        let point = |k| Vec::from_iter(point(k).map(|it| Int::from(i128::from(it))));
        let term = |it: &str| {
        let values = Vec::from_iter(values.split(' ').map(int));
        let whole = checked(&all, 200_000).map(|it| it.is_some());
        let wide = Int::pow2([3, 20, 64, 128][round % 4]);
        order.sort_by_key(|&x| (longest(x), named(x), x));
        self.0 = self
        size[1] += block.clash.len();
        stops += usize::from(checked(&all, 200_000).is_none());
        |k: usize, more: usize| &int(&format!("1{}", "0".repeat(k))) + &Int::from(more as i128);
        }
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
    );
    // (a block, and how many of its claims are proved)
    /// With or without an upper bound on each variable.
    ] {
    ] {
    all.extend((0..45).flat_map(|x| rows(&format!(">= 1 -1:{x}"))));
    assert!(100 * least >= 97 * all_told, "{least} of {all_told}");
    assert!(seen.iter().all(|it| *it), "each block is used");
    assert!(spent.long <= spent.steps);
    assert!(stops <= 5, "{stops} stops");
    assert_eq!(checked(&all, 200), Some(None));
    assert_eq!(checked(&all, 2_000), Some(None));
    assert_eq!(it.given, all.len());
    fn below(&mut self, n: u64) -> u64 {
    fn system(&mut self, bound: Option<i128>) -> Vec<Constraint> {
    fn within(&mut self, n: u64) -> Int {
    for (text, values) in [
    for _ in 0..3000 {
    for _ in 0..7 {
    for most in [200_000, 1_000_000] {
    for round in 0..10_000 {
    for round in 0..1500 {
    for round in 0..6000 {
    for text in [
    Int::from_le_bytes(neg, &wide.to_bytes_le())
    let (answer, spent) = decide(all, vars(all), most);
    let (big, less) = (Int::pow2(1500), &Int::pow2(1500) - &Int::ONE);
    let (mut facts, mut size) = (all.to_vec(), [0; 3]);
    let (mut random, mut all) = (Random(7), Vec::new());
    let (mut random, mut least, mut all_told) = (Random(2), 0, 0);
    let (neg, digits) = text
    let all = rows(
    let all = Vec::from_iter((0..40).rev().map(row));
    let field =
    let large = format!("1{}", "0".repeat(40));
    let mut random = Random(1);
    let mut random = Random(3);
    let mut random = Random(4);
    let mut seen = vec![false; it.blocks.len()];
    let mut stops = 0;
    let mut todo = vec![(0, 0)];
    let named = all.iter().flat_map(|it| &it.a);
    let row = |i: usize| {
    let row = |it: &str| {
    let sum = (row.a.iter()).fold(row.c.clone(), |sum, (x, k)| &sum + &(k * &at[*x]));
    let ten =
    let wide = num_bigint::BigUint::parse_bytes(digits.as_bytes(), 10).expect("digits");
    match answer {
    named.map(|it| it.0 + 1).max().unwrap_or(0)
    size
    sum.is_zero() || !row.eq && sum.is_pos()
    text.split(';')
    while let Some((b, done)) = todo.pop() {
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
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// 45 numbers, each 0 or 1, and seven weighted sums that are each to be half their weights.
/// Claims, terms of clashes, the bits of the longest factor; it panics unless the refutation is one.
/// Rows as in `>= 5 3:0 -2:1; = 0 1:2`: the constant, then each coefficient with its variable.
/// The answer is right, or a stop. Some variables differ by a constant, and some numbers lie at the edge of a machine word.
/// The values, if there are any; the answer is checked. `None`: it stopped.
/// Two numbers spread into fields: the order of the numbers is that of the spread ones.
fn absurd_at_whole_numbers() {
fn an_equation_is_divided_before_it_is_solved() {
fn any_number_of_steps_serves() {
fn checked(all: &[Constraint], most: u64) -> Option<Option<Vec<Int>>> {
fn fields_keep_the_order() {
fn holds(row: &Constraint, at: &[Int]) -> bool {
fn int(text: &str) -> Int {
fn it_stops_at_its_steps() {
fn long_coefficients_and_many_variables() {
fn random_systems_are_decided() {
fn rows(text: &str) -> Vec<Constraint> {
fn size(all: &[Constraint], it: &Refutation) -> [usize; 3] {
fn values_are_least_where_most_rows_tell() {
fn values_are_small() {
fn vars(all: &[Constraint]) -> usize {
impl Random {
struct Random(u64);
use super::*;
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
