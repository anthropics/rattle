


























                    panic!("{who}: one id, {id:?}, for two values: {other:?} and {v:?}");
                early,
                if let Some(other) = self.value_of.insert(id, v.clone()) {
                late ^ before_a.rotate_left(5) ^ before_b.rotate_left(5),
                }
            )
            .collect()
            .map(|_| rng.below(values) as u8)
            bytes: bytes.clone(),
            earlies.clone(),
            ext,
            id_of: HashMap::new(),
            late,
            let before_b = state_before(&make(early, late)?, late);
            let mut word = [0; 8];
            make(
            None => {
            payload(24, 2)
            payload(4, 3)
            self.write_u64(u64::from_le_bytes(word));
            Some(&known) => assert_eq!(id, known, "{who}: one value, two ids: {v:?}"),
            value_of: HashMap::new(),
            word[..chunk.len()].copy_from_slice(chunk);
            xs.swap(i, self.below(i + 1));
            |early, late| [vec![shared; before], vec![early, late], vec![shared; after]].concat();
            |early, late| make(&words(early, late)),
            }
        "byte strings"
        "the kernel's hasher no longer takes its words as this file thinks"
        (0..rng.below(longest + 1))
        (self.next() % n as u64) as usize
        )
        .0
        .expect("a value hashes the word that it was made from")
        .expect("one of the words tried gives a second value");
        .find_map(|early| {
        all.extend(owners.map(|ext| Lit {
        colliding(
        for chunk in bytes.chunks(8) {
        for i in (1..xs.len()).rev() {
        hash_of(x),
        let bytes = bytes_of(words).into();
        let bytes = if k % 3 == 0 {
        let words =
        match self.id_of.get(v) {
        Model {
        noting.finish(),
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
        self.0
        self.0
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 << 17;
        self.0 ^= self.0 >> 7;
        self.hasher.finish()
        self.hasher.write_u64(word);
        self.id_of.insert(v.clone(), id).is_none()
        self.id_of.len()
        self.value_of.iter().map(|(&id, v)| (id, v))
        self.words.push((self.hasher.finish(), word));
        self.write_u64(u64::from(word));
        self.write_u64(u64::from(word));
        self.write_u64(word as u64);
        self.write_usize(bytes.len());
        Some(Lit { ext, bytes })
        }
        }
        }
        }
        } else {
        })
        }));
        };
    );
    /// Bytes go in as the kernel's hasher takes them: eight to a word, the rest padded with zeros,
    /// Checks the id that `who` gave `v` against every earlier answer: equal ids if and only if
    /// equal values. Says whether `v` was new to it.
    /// Every id given so far, with its value.
    /// then their number. ([`state_before`] asserts that the two end alike.)
    ["one", "other"].map(|name| registry.get(name).expect("registered").0)
    [a, b]
    all
    all.dedup();
    all.sort_by_key(|l| (l.ext, l.bytes.clone()));
    assert_eq!(
    assert_eq!(hash_of(&a), hash_of(&b), "the two are to have one hash");
    assert_ne!(a, b, "the two are to be different values");
    assert_ne!(shared, late, "the late word is found again by its value");
    earlies: impl Iterator<Item = u64> + Clone,
    FixedState::default().hash_one(x)
    fn finish(&self) -> u64 {
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn write(&mut self, bytes: &[u8]) {
    fn write_u32(&mut self, word: u32) {
    fn write_u64(&mut self, word: u64) {
    fn write_u8(&mut self, word: u8) {
    fn write_usize(&mut self, word: usize) {
    for k in 0..300 {
    found
    FRAMES.map(framed).into()
    hasher: FixedHasher,
    id_of: HashMap<V, I>,
    late: u64,
    late: u64,
    let a = make(first, late).expect("the first pair of words makes a value");
    let b = earlies
    let before_a = state_before(&a, late);
    let first = earlies.next().expect("a first word");
    let found = noting.words.iter().rev().find(|&&(_, w)| w == word);
    let framed = |(before, after): (usize, usize)| {
    let mut all: Vec<Lit> = Vec::new();
    let mut noting = Noting::default();
    let mut payload = |longest: usize, values: usize| -> Arc<[u8]> {
    let of = |words: &[u64]| {
    let registry = NativeRegistry::new(&OWNERS);
    make: impl Fn(&[u64]) -> Option<T>,
    make: impl Fn(u64, u64) -> Option<T>,
    mut earlies: impl Iterator<Item = u64>,
    pairs(of, 1..3, 7, 9)
    pub fn answered(&mut self, who: &str, v: &V, id: I) -> bool {
    pub fn below(&mut self, n: usize) -> usize {
    pub fn given(&self) -> impl Iterator<Item = (I, &V)> {
    pub fn len(&self) -> usize {
    pub fn new() -> Model<V, I> {
    pub fn new(seed: u64) -> Rng {
    pub fn next(&mut self) -> u64 {
    pub fn shuffle<T>(&mut self, xs: &mut [T]) {
    rng.shuffle(&mut all);
    shared: u64,
    value_of: HashMap<I, V>,
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
    words: Vec<(u64, u64)>,
    x.hash(&mut noting);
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
    };
    };
    };
#![allow(dead_code)]
#[derive(Clone)]
#[derive(Debug)]
#[derive(Default)]
) -> [T; 2] {
) -> Vec<[T; 2]> {
// (each file that has this module uses a part of it)
// ---- one hash, two values ----
// ---- owners of literals ----
// ---- the generator ----
// ---- the model ----
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!   stop meeting in it, and no test says so. Then plant "the comparison answers yes" again.
//!   word, or takes a shorter value for the whole, passes whatever pairs are made.
//! - If an interner stops hashing with `FixedState`, or hashes another form of the value, the pairs
//! - Two values with one hash differ in at least two words. So a comparison that leaves out ONE
//! after a word is a function of `state.rotate_left(5) ^ word`. So two values that differ in an
//! after that keep the two states equal. That is all that is assumed of it, and [`colliding`]
//! An interner finds candidates by a value's hash and then asks of each whether it IS the value.
//! asserts what comes of it: the two hashes are equal.
//! earlier word can be brought back to one state by the choice of a later word, and equal words
//! How much of the hash must agree before it asks differs. The arena's index wants 31 bits and the
//! one hash.
//! only ever answered yes. The pairs that [`colliding`] makes agree in all 64 bits.
//! place in the table, which two values drawn at random never give, so that there the question is
//! The kernel's hasher is public (`store::FixedHasher`), and takes a word at a time. Its state
//! What such pairs cannot show:
//! What the tests of the kernel's interners share: a model, a generator, and different values with
/// `early` and after it the word `late`, or `None` where those two make no value. The `earlies` are
/// A pair with one hash for each of [`FRAMES`]. `make` makes a value that hashes the words given,
/// A small generator of its own, so that every run draws the same.
/// An extension to own literals. Neither an arena nor a task's interner asks it anything.
/// and payloads of up to three words, each under both. No two are equal.
/// in that order, or `None` where they make no value. `shared` is the word that the two share.
/// Literals of both owners: short payloads of few values, so that one payload comes up under both,
/// of those come before, and how many after. A comparison that looked at the head only, or at the
/// Pairs of literals of one owner with one hash.
/// tail only, would take the two of some pair for one.
/// The bytes of some words.
/// The hasher's state before the last word of `x` that is `word`.
/// The kernel's hasher, noting each word that it is given and its state before that word.
/// tried in turn against the first of them.
/// Two different values with one hash. `make(early, late)` makes a value that hashes the word
/// What one interner has been seen to answer. It holds the values themselves, both ways.
/// Where the two words in which a pair differs stand among the words that the two share: how many
const FRAMES: [(usize, usize); 4] = [(0, 0), (2, 2), (2, 0), (0, 2)];
fn state_before<T: Hash>(x: &T, word: u64) -> u64 {
impl Hasher for Noting {
impl NativeExtension for Opaque {
impl Rng {
impl<V: Clone + Eq + Hash + Debug, I: Copy + Eq + Hash + Debug> Model<V, I> {
pub fn bytes_of(words: &[u64]) -> Vec<u8> {
pub fn colliding<T: Hash + Eq + Debug>(
pub fn hash_of<T: Hash + ?Sized>(x: &T) -> u64 {
pub fn literals(rng: &mut Rng, owners: [ExtIx; 2]) -> Vec<Lit> {
pub fn pairs<T: Hash + Eq + Debug>(
pub fn pairs_of_literals(ext: ExtIx) -> Vec<[Lit; 2]> {
pub fn two_owners() -> [ExtIx; 2] {
pub struct Model<V, I> {
pub struct Rng(u64);
static OWNERS: [ExtensionRef; 2] = [&Opaque("one"), &Opaque("other")];
struct Noting {
struct Opaque(&'static str);
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::{FixedHasher, FixedState};
use antt_terms::syntax::Lit;
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::{BuildHasher, Hash, Hasher};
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
}
}
