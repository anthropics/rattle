// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's numbers for the locations in generated modules.
//!
//! antt's cache keeps a module under a hash of all that it holds, these numbers included. A host's location
//! ids may shift with any edit, so each definition's numbers start from a hash of its name instead.

use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::Hash;
use std::hash::Hasher;
use std::mem;
use std::sync::Arc;

use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::report::NO_LOCATION;

#[derive(Default)]
pub(crate) struct Handles {
    /// The location id of each number that is taken.
    taken: HashMap<u32, u32>,
    /// The location id of what an author wrote in a definition, by the definition's number.
    written: HashMap<u32, u32>,
}

impl Handles {
    /// Replaces the location ids in a module that has its path.
    pub(crate) fn number(&mut self, module: &mut Module) {
        let (mut moved, path) = (BTreeMap::<u32, Vec<u32>>::new(), &module.path);
        for definition in &mut module.definitions {
            let mut next = start_for(&(path, &definition.name));
            let written = written_in(definition);
            definition.location_id = self.take(&mut next, definition.location_id);
            if let Some(location_id) = written {
                self.written.insert(definition.location_id, location_id);
            }
            definition.relocate_snippets(|location_id| {
                let handle = self.take(&mut next, location_id);
                moved.entry(location_id).or_default().push(handle);
                handle
            });
        }

        for (location_id, name) in mem::take(&mut module.withheld) {
            let handles = moved.get(&location_id).into_iter().flatten();
            let withheld = handles.map(|&handle| (handle, name.clone()));
