















        let cited = definition.cited_in(&module.path);
        let lines = items.into_iter().map(|item| (piece.clone(), item.clone(), has_line));
        let own = stem(&definition.name, names);
        let piece = by_place.entry(place);
        let piece = piece.or_insert_with(|| module.with_no_items());
        piece.definitions.push(definition);
        related.extend(cited.into_iter().chain([&definition.name]).map(String::as_str));
        rest.passed_on.extend(lines);
        return None;
        return None;
        return None;
        Vec::from_iter(cited.filter(|it| **it != definition.name && stem(it, names) == own))
    bytes.finish()
    bytes.write(key.as_bytes());
    for (definition, cited) in module.definitions.iter().zip(alike).filter(|it| !it.1.is_empty()) {
    for (definition, place) in std::mem::take(&mut module.definitions).into_iter().zip(places) {
    for (piece, has_line, items) in layers.below(name) {
    format!("{module}{LAYERS}")
    if !taken.iter().all(|it| can_be_listed(it)) {
    if by_name.values().any(|it| it.len() > 1) || passed_on.any(|(_, item)| !taken.insert(item)) {
    if module.definitions.len() < FEWEST_DEFINITIONS {
    layers.passed_on.clear();
    let (mut layers, mut rest) = (Pieces::new(all, module), Pieces::new(BTreeMap::new(), module));
    let alike = threads::map(&module.definitions, threads, |definition| {
    let all = layers.all.into_values().flat_map(|piece| piece.definitions);
    let all = name_by_place(&layers_of(name), module, by_place, number, None);
    let by_name = module.by_name();
    let columns = (module.definitions.len() / DEFINITIONS_PER_COLUMN + 1).next_power_of_two();
    let columns = columns.min(MOST_COLUMNS) as u64;
    let kept = Pieces::kept_by_level(module, &places, threads);
    let key = if related.contains(least) { stem(least, names) } else { least };
    let least = cycle.iter().map(|it| &it.name).min().map_or("", String::as_str);
    let mut beginnings = name.match_indices('-').map(|(end, _)| &name[..end]);
    let mut by_name = HashMap::<_, _>::from_iter(all.map(|it| (it.name.clone(), it)));
    let mut by_place = BTreeMap::new();
    let mut bytes = Bytes::default();
    let mut passed_on = module.passed_on.iter();
    let mut related = HashSet::new();
    let mut taken = HashSet::<&String>::from_iter(by_name.keys().copied());
    let names = HashSet::from_iter(by_name.keys().map(|it| it.as_str()));
    let number = |place: &Place| place.number_in_layers();
    let order = module.definitions.iter().map(|it| it.name.clone()).collect();
    let places = places(module, |cycle| column_of(cycle, &names, &related) % columns, threads);
    let related = related(module, &names, threads);
    let shortest = beginnings.find(|it| names.contains(it)).unwrap_or(name);
    library.ends_with(LAYERS)
    module
    module.below.clear();
    module.definitions = order.iter().filter_map(|name| by_name.remove(name)).collect();
    related
    rest.emptied = Some(Box::new((std::mem::take(module), order)));
    rest.kept = kept;
    shortest.rsplit_once('-').map_or(shortest, |it| it.0)
    Some((layers, rest))
    }
    }
    }
    }
    }
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! can reach one without opening the module (`stand_ins.rs`).
//! Divides a large exported module in layers of several columns. A piece cites only earlier pieces.
//! The pieces are in a library of their own, and the module only passes their items on. So a later check
/// A piece is part of its items' names in an interface. So a place goes only by names that begin alike and
/// by citations, and an edit mostly renames only what cites the edited definition or begins as it does. A new
/// number of columns renames nearly all.
/// Takes the module's definitions, and returns the library of its layers and the module itself. Constructors
/// That is `f` for each of the definitions `f-a`, `f-b` and `f-b-c`.
/// that share a name would have to share a piece, so a module with namesakes stays as it is.
/// The definitions that cite one with the same stem, or are cited by one. Those share a column.
/// The library of a module's layers has its name and this, in which no path's names end when they are joined.
/// The module as it was before it was divided.
/// Whether only the libraries that are told so may name it.
const DEFINITIONS_PER_COLUMN: usize = 256;
const FEWEST_DEFINITIONS: usize = 512;
const MOST_COLUMNS: usize = 12;
fn column_of(cycle: &[&Definition], names: &HashSet<&str>, related: &HashSet<&str>) -> u64 {
fn related<'a>(module: &'a Module, names: &HashSet<&str>, threads: usize) -> HashSet<&'a str> {
fn stem<'a>(name: &'a str, names: &HashSet<&str>) -> &'a str {
pub(crate) const LAYERS: &str = "-'";
pub(crate) fn in_layers(name: &str, module: &mut Module, threads: usize) -> Option<(Pieces, Pieces)> {
pub(crate) fn is_set_apart(library: &str) -> bool {
pub(crate) fn layers_of(module: &str) -> String {
pub(crate) fn rejoin(layers: Pieces, (mut module, order): (Module, Vec<String>)) -> Module {
use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::pieces::homes::can_be_listed;
use crate::pieces::name_by_place;
use crate::pieces::Pieces;
use crate::pieces::Place;
use crate::pieces::places;
use crate::threads;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::HashSet;
use std::hash::Hasher;
}
}
}
}
}
}
}
