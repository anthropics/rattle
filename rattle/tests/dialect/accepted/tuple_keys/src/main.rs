// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of a tuple that is written in a lookup are coerced to those of the map's or the set's key.

use std::collections::{BTreeSet, HashMap};

fn main() {
    let deck = String::from("upper");
