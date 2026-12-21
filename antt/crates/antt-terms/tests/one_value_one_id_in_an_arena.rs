// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In an arena of terms, equal ids if and only if equal values: levels, names, literals.
//!
//! The piece `arena-interning`. Its contract, in plain
//! words: "In one arena, between two resets, a level, a literal or a name has exactly one id:
//! `level(a) == level(b)` iff `a == b`, and the id reads back as the value. A value that the
//! arena's snapshot holds keeps its final id. Rules lean on both directions of the iff."
//!
//! Here that is held on drawn values in drawn orders, against a model that keeps the values
//! themselves. There is one driver (`Terms::new`) and a new task over it (`Terms::over`) in each
//! round. The driver goes on interning behind the task's back, and in every second round publishes
//! that too. Among the values are pairs with one hash ([`interning::pairs`]): without them no arena
//! is ever asked to tell two candidates apart.
//!
//! NOT held here: "between two resets". A task's `reset` is not public, so nothing here is held
//! across one. And what [`interning`]'s head says that no pair with one hash can show.
//!
//! `a_task_reads_what_the_driver_interned.rs` has the sizes (long names, payloads past 2¹⁶ bytes)
//! at one value each.

#[path = "common/interning.rs"]
mod interning;

use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{LevelId, Lit, LitId, Name, Terms};
use interning::{Model, Rng, bytes_of, colliding, literals, pairs, pairs_of_literals, two_owners};
use std::fmt::Debug;
use std::hash::Hash;

/// A kind of thing that an arena interns.
trait Kind {
    type Value: Clone + Eq + Hash + Debug;
    type Id: Copy + Eq + Hash + Debug;
    /// The id, and whether the arena says that this call added the value, if it says.
    fn intern(ts: &Terms, v: &Self::Value) -> (Self::Id, Option<bool>);
    fn read(ts: &Terms, id: Self::Id) -> Self::Value;
}

struct Levels;
impl Kind for Levels {
    type Value = Level;
    type Id = LevelId;
    fn intern(ts: &Terms, l: &Level) -> (LevelId, Option<bool>) {
        (ts.level(l.clone()), None)
    }
    fn read(ts: &Terms, id: LevelId) -> Level {
        ts.get_level(id)
    }
}

struct Names;
impl Kind for Names {
    type Value = String;
    type Id = Name;
    fn intern(ts: &Terms, s: &String) -> (Name, Option<bool>) {
        (ts.name(s), None)
    }
    fn read(ts: &Terms, n: Name) -> String {
        ts.name_str(n).to_string()
    }
}

struct Literals;
impl Kind for Literals {
    type Value = Lit;
    type Id = LitId;
    fn intern(ts: &Terms, l: &Lit) -> (LitId, Option<bool>) {
        let (id, added) = ts.lit(l.clone());
        (id, Some(added))
    }
    fn read(ts: &Terms, id: LitId) -> Lit {
        ts.get_lit(id)
    }
}

/// Has `ts` intern `v`, and holds the answer to all that `ts` has answered before.
fn intern<K: Kind>(seen: &mut Model<K::Value, K::Id>, ts: &Terms, who: &str, v: &K::Value) {
    let (id, added) = K::intern(ts, v);
    let new = seen.answered(who, v, id);
    assert!(
        added.is_none_or(|added| added == new),
        "{who}: the arena says {added:?} to whether it added {v:?}; it was new: {new}"
    );
    assert_eq!(
        K::read(ts, id),
        *v,
        "{who}: {id:?} does not read back as its value"
    );
}

/// Every id given still reads back as its value.
fn reads_back<K: Kind>(seen: &Model<K::Value, K::Id>, ts: &Terms, who: &str) {
    for (id, v) in seen.given() {
        assert_eq!(
            K::read(ts, id),
            *v,
            "{who}: {id:?} no longer reads back as its value"
        );
    }
}

const ROUNDS: usize = 4;

/// What each test says if its counts move.
const TOTALS: &str = "the values drawn from, the pairs with one hash, the values that the driver \
                      holds at the end: not what they were. If that was meant, write the new \
                      counts here";

/// `pool` is the values, `pairs` some more, two and two with one hash. `again` makes an equal value
/// anew, as another caller would come by it. Gives the number of values that the driver holds at
/// the end.
fn one_value_one_id<K: Kind>(
    seed: u64,
    pool: &[K::Value],
    pairs: &[[K::Value; 2]],
    again: impl Fn(&mut Rng, &K::Value) -> K::Value,
) -> usize {
    type Seen<K> = Model<<K as Kind>::Value, <K as Kind>::Id>;
    let rng = &mut Rng::new(seed);
    let driver = &Terms::new();
    // as many draws as there are values to draw from, so that many come up again; then `surely`
    let mut draw =
        |seen: &mut Seen<K>, ts: &Terms, who: &str, from: &[K::Value], surely: &[&K::Value]| {
            let drawn: Vec<usize> = (0..from.len()).map(|_| rng.below(from.len())).collect();
            for v in drawn
                .into_iter()
                .map(|k| &from[k])
                .chain(surely.iter().copied())
            {
                intern::<K>(seen, ts, who, &again(rng, v));
            }
        };
    let one_of_each_pair: Vec<&K::Value> = pairs.iter().map(|[a, _]| a).collect();
    let both_of_each_pair: Vec<&K::Value> = pairs.iter().flatten().collect();
    let mut by_the_driver = Model::new();
    for round in 1..=ROUNDS {
        // (the driver has a larger part of the pool to draw from in each round)
        let part = |rounds: usize| &pool[..pool.len() * rounds / (ROUNDS + 1)];
        {
            // names, levels and literals are final though a scratch region is open
            let _region = (round % 2 == 0).then(|| driver.scratch());
            // (of each pair the first task's snapshot holds one, so that the other is new to it)
