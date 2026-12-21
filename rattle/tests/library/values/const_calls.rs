// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library's functions that a constant or a static can call.

use std::alloc::Layout;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, DefaultHasher};
use std::io::Cursor;
use std::ops::RangeInclusive;
use std::path::PathBuf;
use std::sync::Mutex;

type Fixed = BuildHasherDefault<DefaultHasher>;

static COUNTS: Mutex<HashMap<u8, u32, Fixed>> = Mutex::new(HashMap::with_hasher(Fixed::new()));
static SEEN: Mutex<HashSet<u8, Fixed>> = Mutex::new(HashSet::with_hasher(Fixed::new()));
static FOLDER: Mutex<PathBuf> = Mutex::new(PathBuf::new());

const DIGIT: Option<u32> = 'c'.to_digit(16);
const ORDER: Ordering = Ordering::Less.reverse();
const IS_LAYOUT: bool = Layout::from_size_align(8, 3).is_ok();
const CURSOR: Cursor<[u8; 2]> = Cursor::new([1, 2]);
