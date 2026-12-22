



    assert!(!chords.contains(&('c', &[0, 7])));
    assert!(!fares.contains_key(&(&deck, 2)));
    assert!(chords.contains(&('c', &[0, 4, 7])));
    assert!(fares.get(&(&deck, 1)) == Some(&40));
    chords.insert(('c', &[0, 4, 7]));
    let deck = String::from("upper");
    let fares = HashMap::from([(("upper", 1), 40), (("lower", 1), 25)]);
    let mut chords = BTreeSet::<(char, &[u8])>::new();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The parts of a tuple that is written in a lookup are coerced to those of the map's or the set's key.
fn main() {
use std::collections::{BTreeSet, HashMap};
}
