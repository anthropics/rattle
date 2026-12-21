// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds each generated definition's lower bound on the logic's level.
//!
//! A definition has the greatest bound among its own and those of the items that it cites, so that it can
//! pass them its own level. A type's values take no level at all, unless they need one.

use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::hash_map::Entry;

use antt_terms::store::FixedState;

use crate::levels::Level;
use crate::module::Definition;
use crate::module::Module;
use crate::project::Path;

/// What a citation has to know of an item.
#[derive(Clone, Debug, Default, Hash)]
pub(crate) struct Floor {
    /// Of its further levels.
    pub(crate) keys: Vec<u64>,
    pub(crate) least: Level,
    /// The variable of each whose number it takes, by its index.
    pub(crate) numbers: BTreeMap<u32, String>,
    pub(crate) takes_no_level: bool,
}

/// In place of an item's constant, when floors are encoded.
const NO_LEVEL: &str = "none";

/// Only the items that have a bound, a further level or no level, by module and then by name.
#[derive(Debug, Default)]
pub(crate) struct Floors(Map<Vec<String>, Map<String, Floor>>);

type Map<K, V> = HashMap<K, V, FixedState>;

/// An author's item `f` in the first library has the type `f` + suffix in the second.
pub(crate) struct TypedBy {
    pub(crate) written: Path,
    pub(crate) generated: Path,
    pub(crate) suffix: String,
}

impl Floors {
    fn of(&self, module: &Path, item: &str) -> Option<&Floor> {
        self.0.get(module.names())?.get(item)
    }

    fn insert(&mut self, module: &[String], item: &str, floor: Floor) {
        match self.0.get_mut(module) {
            Some(items) => _ = items.insert(item.to_string(), floor),
            None => _ = self.0.insert(module.to_vec(), Map::from_iter([(item.to_string(), floor)])),
        }
    }

    /// Gives the module's definitions their bounds, given those of the modules that it imports.
    pub(crate) fn add(&mut self, module: &mut Module, typed_by: &[TypedBy], threads: usize) {
        for (from, item) in &module.passed_on {
            if let Some(floor) = self.of(from, item).cloned() {
                if floor.takes_no_level {
                    module.passed_on_with_no_level.insert(item.clone());
                }
                self.insert(module.path.names(), item, floor);
            }
        }
        if !module.has_level {
            return;
        }

        let mut found = Map::default();
        let generated = |path: &Path| module.is_generated(path);
        let by_name = module.by_name();
        for cycle in module.groups(threads) {
            let (mut floor, mut uses_levels) = (Floor::default(), false);
            if self.needs_no_level(module, &by_name, &cycle) {
                floor.takes_no_level = true;
                for name in cycle.iter().map(|it| &it.name) {
                    self.insert(module.path.names(), name, floor.clone());
                }
                continue;
            }

            for definition in &cycle {
                uses_levels |=
                    self.raise(&mut floor, definition, (typed_by, &generated), &mut found);
            }
            if !uses_levels {
                floor.least.above_further.clear();
            }

            for definition in cycle {
                let further = definition.signature.further.iter().filter(|_| uses_levels);
                floor.keys = Vec::from_iter(further.map(|it| it.key));
                if floor.least != Level::default() {
                    for name in definition.names() {
                        self.insert(module.path.names(), name, floor.clone());
                    }
                }
            }
        }

        let owned = |((from, item), floor): ((&Path, &String), _)| ((from.clone(), item.clone()), floor);
        module.cited_floors = found.into_iter().map(owned).collect();
        for definition in &mut module.definitions {
            let floor = self.of(&module.path, &definition.name);
            let floor = floor.cloned().unwrap_or_default();
            definition.signature.further.truncate(floor.keys.len());
            definition.signature.least = floor.least;
            definition.numbers = floor.numbers;
            definition.signature.has_no_level |= floor.takes_no_level;
        }
    }

    /// Whether these may go with no level, name none, and cite only items that take none. A folder's
    /// item counts as one of those unless the citation writes its level.
    fn needs_no_level(
        &self,
        module: &Module,
        by_name: &Map<&String, Vec<usize>>,
        cycle: &[&Definition],
    ) -> bool {
        let is_marked =
            |from: &Path, item: &str| self.of(from, item).is_some_and(|it| it.takes_no_level);

        // A constructor counts only if every type that has one of its name takes no level.
        let is_own = |item: &String| {
            let by_its_definition =
                |&index: &usize| is_marked(&module.path, &module.definitions[index].name);
            cycle.iter().any(|it| it.name == *item)
                || by_name
