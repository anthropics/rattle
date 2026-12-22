

















                      counts here";
                      holds at the end: not what they were. If that was meant, write the new \
                "the driver",
                &both_of_each_pair
                &mut by_the_driver,
                &one_of_each_pair
                .chain(surely.iter().copied())
                .collect()
                .collect();
                .into_iter()
                .map(|_| (LevelParam(rng.below(9) as u32), rng.next() % 5))
                .map(|_| letters[rng.below(letters.len())])
                .map(|k| &from[k])
                driver,
                intern::<K>(seen, ts, who, &again(rng, v));
                part(round),
                surely,
            "{who}: {id:?} no longer reads back as its value"
            &both_of_each_pair,
            &mut by_the_driver,
            (0..rng.below(12))
            );
            *v,
            .filter(|s| s.is_ascii())
            .ok()
            // (of each pair the first task's snapshot holds one, so that the other is new to it)
            // names, levels and literals are final though a scratch region is open
            b'a' + (k / 26_u64.pow(place as u32) % 26) as u8
            behind,
            draw(
            driver,
            driver.settle();
            for v in drawn
            K::read(ts, id),
            let _region = (round % 2 == 0).then(|| driver.scratch());
            let drawn: Vec<usize> = (0..from.len()).map(|_| rng.below(from.len())).collect();
            let summands: Vec<_> = (0..rng.below(7))
            let surely = if round == 1 {
            Level::from_summands(rng.next() % 4, &summands).expect("far below Level::LIMIT")
            part(round + 1),
            {
            }
            } else {
            };
        "{TOTALS}"
        "{TOTALS}"
        "{TOTALS}"
        "{who}: the arena says {added:?} to whether it added {v:?}; it was new: {new}"
        "{who}: {id:?} does not read back as its value"
        (0..64).map(|k| Level::LIMIT - k),
        (288, 4, 277),
        (321, 5, 307),
        (335, 4, 318),
        (id, Some(added))
        (pool.len(), with_one_hash.len(), held),
        (pool.len(), with_one_hash.len(), held),
        (pool.len(), with_one_hash.len(), held),
        (ts.level(l.clone()), None)
        (ts.name(s), None)
        );
        );
        *v,
        .collect();
        .collect();
        .map(|_| {
        .map(|_| {
        // (the driver has a larger part of the pool to draw from in each round)
        // the task's snapshot holds what the driver has interned so far, under the driver's ids
        // what the driver interns from now on the task does not see, published or not
        5,
        added.is_none_or(|added| added == new),
        assert_eq!(
        bytes: l.bytes.to_vec().into(),
        draw(
        draw(&mut by_the_task, task, "a task", pool, &both_of_each_pair);
        draw(&mut by_the_task, task, gone_on, pool, &both_of_each_pair);
        driver.settle();
        ext: l.ext,
        if round % 2 == 1 {
        K::read(ts, id),
        let (id, added) = ts.lit(l.clone());
        let (n, summands) = l.summands();
        let behind = "the driver, behind a task";
        let constant = Level::from_summands(n, &[]);
        let gone_on = "a task behind which the driver went on";
        let lower = Level::from_summands(rng.next() % (n + 1), &written);
        let mut by_the_task = by_the_driver.clone();
        let mut written = [summands, &summands[..rng.below(summands.len() + 1)]].concat();
        let own = "a level's own summands make a level";
        let part = |rounds: usize| &pool[..pool.len() * rounds / (ROUNDS + 1)];
        let summands: Vec<_> = (0..).map(LevelParam).zip(offsets.iter().copied()).collect();
        let task = &Terms::over(driver.shared());
        Level::from_summands(Level::LIMIT, &summands)
        lower.expect(own).max(&constant.expect(own))
        of_a_constant,
        reads_back::<K>(&by_the_driver, driver, "the driver");
        reads_back::<K>(&by_the_task, task, "a task");
        rng.shuffle(&mut written);
        String::from_utf8(bytes_of(words))
        ts.get_level(id)
        ts.get_lit(id)
        ts.name_str(n).to_string()
        u64::from_le_bytes(std::array::from_fn(|place| {
        {
        |n, k| Level::from_summands(n, &[(LevelParam(0), k)]).filter(|l| l.summands().0 == n);
        |seen: &mut Seen<K>, ts: &Terms, who: &str, from: &[K::Value], surely: &[&K::Value]| {
        }
        }
        })
        })
        }))
        };
    ));
    );
    );
    );
    );
    );
    // (large, so that no parameter's number and no length is taken for one of them)
    // (the k-th word of eight small letters; about one in 256 gives a second word that is ASCII)
    // and two that differ in the constant, which is hashed first, and in a parameter's offset
    // as many draws as there are values to draw from, so that many come up again; then `surely`
    // levels with one hash: the words are the offsets of as many parameters, under one constant
    // names with one hash: the words are eight letters each, if they are ASCII
    // the same level again, from its summands in another order and with some of them twice
    /// The id, and whether the arena says that this call added the value, if it says.
    again: impl Fn(&mut Rng, &K::Value) -> K::Value,
    assert!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    by_the_driver.len()
    fn intern(ts: &Terms, l: &Level) -> (LevelId, Option<bool>) {
    fn intern(ts: &Terms, l: &Lit) -> (LitId, Option<bool>) {
    fn intern(ts: &Terms, s: &String) -> (Name, Option<bool>) {
    fn intern(ts: &Terms, v: &Self::Value) -> (Self::Id, Option<bool>);
    fn read(ts: &Terms, id: LevelId) -> Level {
    fn read(ts: &Terms, id: LitId) -> Lit {
    fn read(ts: &Terms, id: Self::Id) -> Self::Value;
    fn read(ts: &Terms, n: Name) -> String {
    for (id, v) in seen.given() {
    for round in 1..=ROUNDS {
    let (id, added) = K::intern(ts, v);
    let again = |_: &mut Rng, l: &Lit| Lit {
    let again = |_: &mut Rng, s: &String| s.chars().collect();
    let again = |rng: &mut Rng, l: &Level| {
    let both_of_each_pair: Vec<&K::Value> = pairs.iter().flatten().collect();
    let driver = &Terms::new();
    let held = one_value_one_id::<Levels>(12, &pool, &with_one_hash, again);
    let held = one_value_one_id::<Literals>(32, &pool, &with_one_hash, again);
    let held = one_value_one_id::<Names>(22, &pool, &with_one_hash, again);
    let letters = ["a", "b", "x", "_", "0", "λ", "ℕ", "𝕀", "\0", " "];
    let mut by_the_driver = Model::new();
    let mut draw =
    let mut pool: Vec<Level> = (0..400)
    let mut pool: Vec<String> = (0..400)
    let mut with_one_hash = pairs(of_offsets, 2_000_000..2_000_064, 1_000_003, 1_000_001);
    let new = seen.answered(who, v, id);
    let of_a_constant =
    let of_letters = |words: &[u64]| {
    let of_offsets = |offsets: &[u64]| {
    let one_of_each_pair: Vec<&K::Value> = pairs.iter().map(|[a, _]| a).collect();
    let owners = two_owners();
    let pool = literals(&mut Rng::new(31), owners);
    let rng = &mut Rng::new(11);
    let rng = &mut Rng::new(21);
    let rng = &mut Rng::new(seed);
    let with_one_hash = pairs(of_letters, (0..100_000).map(word), word(0), word(1));
    let with_one_hash = pairs_of_literals(owners[0]);
    let word = |k: u64| {
    pairs: &[[K::Value; 2]],
    pool.dedup();
    pool.dedup();
    pool.sort();
    pool.sort_by_key(|l| format!("{l:?}"));
    pool: &[K::Value],
    rng.shuffle(&mut pool);
    rng.shuffle(&mut pool);
    seed: u64,
    type Id = LevelId;
    type Id = LitId;
    type Id = Name;
    type Id: Copy + Eq + Hash + Debug;
    type Seen<K> = Model<<K as Kind>::Value, <K as Kind>::Id>;
    type Value = Level;
    type Value = Lit;
    type Value = String;
    type Value: Clone + Eq + Hash + Debug;
    with_one_hash.push(colliding(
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
    };
    };
    };
#[path = "common/interning.rs"]
#[test]
#[test]
#[test]
) -> usize {
// ---- levels ----
// ---- literals ----
// ---- names ----
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! `a_task_reads_what_the_driver_interned.rs` has the sizes (long names, payloads past 2¹⁶ bytes)
//! `level(a) == level(b)` iff `a == b`, and the id reads back as the value. A value that the
//! across one. And what [`interning`]'s head says that no pair with one hash can show.
//! arena's snapshot holds keeps its final id. Rules lean on both directions of the iff."
//! at one value each.
//! Here that is held on drawn values in drawn orders, against a model that keeps the values
//! In an arena of terms, equal ids if and only if equal values: levels, names, literals.
//! is ever asked to tell two candidates apart.
//! NOT held here: "between two resets". A task's `reset` is not public, so nothing here is held
//! round. The driver goes on interning behind the task's back, and in every second round publishes
//! that too. Among the values are pairs with one hash ([`interning::pairs`]): without them no arena
//! The piece `arena-interning`. Its contract, in plain
//! themselves. There is one driver (`Terms::new`) and a new task over it (`Terms::over`) in each
//! words: "In one arena, between two resets, a level, a literal or a name has exactly one id:
/// `pool` is the values, `pairs` some more, two and two with one hash. `again` makes an equal value
/// A kind of thing that an arena interns.
/// anew, as another caller would come by it. Gives the number of values that the driver holds at
/// Every id given still reads back as its value.
/// Has `ts` intern `v`, and holds the answer to all that `ts` has answered before.
/// the end.
/// What each test says if its counts move.
const ROUNDS: usize = 4;
const TOTALS: &str = "the values drawn from, the pairs with one hash, the values that the driver \
fn a_level_has_one_id_and_an_id_one_level() {
fn a_literal_has_one_id_and_an_id_one_literal() {
fn a_name_has_one_id_and_an_id_one_name() {
fn intern<K: Kind>(seen: &mut Model<K::Value, K::Id>, ts: &Terms, who: &str, v: &K::Value) {
fn one_value_one_id<K: Kind>(
fn reads_back<K: Kind>(seen: &Model<K::Value, K::Id>, ts: &Terms, who: &str) {
impl Kind for Levels {
impl Kind for Literals {
impl Kind for Names {
mod interning;
struct Levels;
struct Literals;
struct Names;
trait Kind {
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{LevelId, Lit, LitId, Name, Terms};
use interning::{Model, Rng, bytes_of, colliding, literals, pairs, pairs_of_literals, two_owners};
use std::fmt::Debug;
use std::hash::Hash;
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
