// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the tests of the kernel's interners share: a model, a generator, and different values with
//! one hash.
//!
//! An interner finds candidates by a value's hash and then asks of each whether it IS the value.
//! How much of the hash must agree before it asks differs. The arena's index wants 31 bits and the
//! place in the table, which two values drawn at random never give, so that there the question is
//! only ever answered yes. The pairs that [`colliding`] makes agree in all 64 bits.
//!
//! The kernel's hasher is public (`store::FixedHasher`), and takes a word at a time. Its state
//! after a word is a function of `state.rotate_left(5) ^ word`. So two values that differ in an
//! earlier word can be brought back to one state by the choice of a later word, and equal words
//! after that keep the two states equal. That is all that is assumed of it, and [`colliding`]
//! asserts what comes of it: the two hashes are equal.
//!
//! What such pairs cannot show:
//! - Two values with one hash differ in at least two words. So a comparison that leaves out ONE
//!   word, or takes a shorter value for the whole, passes whatever pairs are made.
//! - If an interner stops hashing with `FixedState`, or hashes another form of the value, the pairs
//!   stop meeting in it, and no test says so. Then plant "the comparison answers yes" again.
// (each file that has this module uses a part of it)
#![allow(dead_code)]

use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::{FixedHasher, FixedState};
use antt_terms::syntax::Lit;
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::{BuildHasher, Hash, Hasher};
use std::sync::Arc;

// ---- the model ----

/// What one interner has been seen to answer. It holds the values themselves, both ways.
#[derive(Clone)]
pub struct Model<V, I> {
    id_of: HashMap<V, I>,
    value_of: HashMap<I, V>,
}

impl<V: Clone + Eq + Hash + Debug, I: Copy + Eq + Hash + Debug> Model<V, I> {
    pub fn new() -> Model<V, I> {
        Model {
            id_of: HashMap::new(),
            value_of: HashMap::new(),
        }
    }

    /// Checks the id that `who` gave `v` against every earlier answer: equal ids if and only if
    /// equal values. Says whether `v` was new to it.
    pub fn answered(&mut self, who: &str, v: &V, id: I) -> bool {
        match self.id_of.get(v) {
            Some(&known) => assert_eq!(id, known, "{who}: one value, two ids: {v:?}"),
            None => {
                if let Some(other) = self.value_of.insert(id, v.clone()) {
                    panic!("{who}: one id, {id:?}, for two values: {other:?} and {v:?}");
                }
            }
        }
        self.id_of.insert(v.clone(), id).is_none()
    }

    /// Every id given so far, with its value.
    pub fn given(&self) -> impl Iterator<Item = (I, &V)> {
        self.value_of.iter().map(|(&id, v)| (id, v))
    }

    pub fn len(&self) -> usize {
        self.id_of.len()
    }
}

// ---- one hash, two values ----

pub fn hash_of<T: Hash + ?Sized>(x: &T) -> u64 {
    FixedState::default().hash_one(x)
}

/// The kernel's hasher, noting each word that it is given and its state before that word.
#[derive(Default)]
struct Noting {
    hasher: FixedHasher,
    words: Vec<(u64, u64)>,
}

impl Hasher for Noting {
    fn finish(&self) -> u64 {
        self.hasher.finish()
    }
    /// Bytes go in as the kernel's hasher takes them: eight to a word, the rest padded with zeros,
    /// then their number. ([`state_before`] asserts that the two end alike.)
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
        self.write_usize(bytes.len());
    }
    fn write_u64(&mut self, word: u64) {
        self.words.push((self.hasher.finish(), word));
        self.hasher.write_u64(word);
    }
    fn write_u8(&mut self, word: u8) {
        self.write_u64(u64::from(word));
    }
    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }
    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
}

/// The hasher's state before the last word of `x` that is `word`.
fn state_before<T: Hash>(x: &T, word: u64) -> u64 {
    let mut noting = Noting::default();
    x.hash(&mut noting);
    assert_eq!(
        noting.finish(),
        hash_of(x),
        "the kernel's hasher no longer takes its words as this file thinks"
    );
    let found = noting.words.iter().rev().find(|&&(_, w)| w == word);
    found
        .expect("a value hashes the word that it was made from")
        .0
}

/// Two different values with one hash. `make(early, late)` makes a value that hashes the word
/// `early` and after it the word `late`, or `None` where those two make no value. The `earlies` are
/// tried in turn against the first of them.
