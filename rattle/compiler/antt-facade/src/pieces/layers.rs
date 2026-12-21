// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides a large exported module in layers of several columns. A piece cites only earlier pieces.
//!
//! The pieces are in a library of their own, and the module only passes their items on. So a later check
//! can reach one without opening the module (`stand_ins.rs`).

use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::HashSet;
use std::hash::Hasher;

use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::pieces::Pieces;
use crate::pieces::Place;
use crate::pieces::homes::can_be_listed;
use crate::pieces::name_by_place;
use crate::pieces::places;
use crate::threads;

const FEWEST_DEFINITIONS: usize = 512;
const DEFINITIONS_PER_COLUMN: usize = 256;
const MOST_COLUMNS: usize = 12;

/// The library of a module's layers has its name and this, in which no path's names end when they are joined.
pub(crate) const LAYERS: &str = "-'";

pub(crate) fn layers_of(module: &str) -> String {
    format!("{module}{LAYERS}")
}

/// Whether only the libraries that are told so may name it.
pub(crate) fn is_set_apart(library: &str) -> bool {
    library.ends_with(LAYERS)
}

/// Takes the module's definitions, and returns the library of its layers and the module itself. Constructors
/// that share a name would have to share a piece, so a module with namesakes stays as it is.
pub(crate) fn in_layers(name: &str, module: &mut Module, threads: usize) -> Option<(Pieces, Pieces)> {
    if module.definitions.len() < FEWEST_DEFINITIONS {
        return None;
    }
    let by_name = module.by_name();
    let mut taken = HashSet::<&String>::from_iter(by_name.keys().copied());
    let mut passed_on = module.passed_on.iter();
    if by_name.values().any(|it| it.len() > 1) || passed_on.any(|(_, item)| !taken.insert(item)) {
        return None;
    }
    if !taken.iter().all(|it| can_be_listed(it)) {
        return None;
    }

    let names = HashSet::from_iter(by_name.keys().map(|it| it.as_str()));
    let related = related(module, &names, threads);
    let columns = (module.definitions.len() / DEFINITIONS_PER_COLUMN + 1).next_power_of_two();
    let columns = columns.min(MOST_COLUMNS) as u64;
    let places = places(module, |cycle| column_of(cycle, &names, &related) % columns, threads);
    let kept = Pieces::kept_by_level(module, &places, threads);
    let order = module.definitions.iter().map(|it| it.name.clone()).collect();
