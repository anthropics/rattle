









        *COUNTS.lock().unwrap().entry(key).or_insert(0) += 1;
        SEEN.lock().unwrap().insert(key);
    (*range.start(), *range.end())
    (place.take(), place)
    FOLDER.lock().unwrap().push("here");
    for key in [1, 2, 1] {
    println!("{:?} {}", COUNTS.lock().unwrap().get(&1), SEEN.lock().unwrap().len());
    println!("{:?}", ends(&(13..=19)));
    println!("{DIGIT:?} {ORDER:?} {IS_LAYOUT} {} {TAKEN:?}", CURSOR.position());
    println!("{}", FOLDER.lock().unwrap().display());
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The library's functions that a constant or a static can call.
const CURSOR: Cursor<[u8; 2]> = Cursor::new([1, 2]);
const DIGIT: Option<u32> = 'c'.to_digit(16);
const fn ends(range: &RangeInclusive<u8>) -> (u8, u8) {
const fn taken(mut place: Option<u8>) -> (Option<u8>, Option<u8>) {
const IS_LAYOUT: bool = Layout::from_size_align(8, 3).is_ok();
const ORDER: Ordering = Ordering::Less.reverse();
const TAKEN: (Option<u8>, Option<u8>) = taken(Some(4));
fn main() {
static COUNTS: Mutex<HashMap<u8, u32, Fixed>> = Mutex::new(HashMap::with_hasher(Fixed::new()));
static FOLDER: Mutex<PathBuf> = Mutex::new(PathBuf::new());
static SEEN: Mutex<HashSet<u8, Fixed>> = Mutex::new(HashSet::with_hasher(Fixed::new()));
type Fixed = BuildHasherDefault<DefaultHasher>;
use std::alloc::Layout;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, DefaultHasher};
use std::io::Cursor;
use std::ops::RangeInclusive;
use std::path::PathBuf;
use std::sync::Mutex;
}
}
}
