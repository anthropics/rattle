











                && let Entry::Vacant(free) = self.taken.entry(handle)
                free.insert(location_id);
                handle
                let handle = self.take(&mut next, location_id);
                moved.entry(location_id).or_default().push(handle);
                return handle;
                self.written.insert(definition.location_id, location_id);
            *next = next.wrapping_add(1);
            definition.location_id = self.take(&mut next, definition.location_id);
            definition.relocate_snippets(|location_id| {
            if handle != NO_LOCATION
            if let Some(location_id) = written {
            let handle = *next;
            let handles = moved.get(&location_id).into_iter().flatten();
            let mut next = start_for(&(path, &definition.name));
            let withheld = handles.map(|&handle| (handle, name.clone()));
            let written = written_in(definition);
            module.withheld.extend(withheld);
            return NO_LOCATION;
            self.take(&mut start_for(&(path, import)), location_id)
            {
            }
            }
            });
        (_, only, _) => only,
        (NO_LOCATION, ..) => None,
        (own, Some(_), Some(_)) => Some(own),
        for (location_id, name) in mem::take(&mut module.withheld) {
        for definition in &mut module.definitions {
        if location_id == NO_LOCATION {
        imports.relocate(&moved, |location_id, import| {
        let (mut moved, path) = (BTreeMap::<u32, Vec<u32>>::new(), &module.path);
        let imports = Arc::make_mut(&mut module.authors_imports);
        loop {
        self.taken.get(&handle).copied().unwrap_or(NO_LOCATION)
        self.written.get(&definition).copied()
        }
        }
        }
        }
        });
    /// Replaces the location ids in a module that has its path.
    /// Takes the first free number from `next` on.
    /// The location id of each number that is taken.
    /// The location id of what an author wrote in a definition, by the definition's number.
    bytes.finish() as u32
    fn take(&mut self, next: &mut u32, location_id: u32) -> u32 {
    let mut bytes = Bytes::default();
    let mut snippets = definition.snippet_ids().filter(|it| *it != NO_LOCATION);
    match (definition.location_id, snippets.next(), snippets.next()) {
    names.hash(&mut bytes);
    pub(crate) fn location_id(&self, handle: u32) -> u32 {
    pub(crate) fn number(&mut self, module: &mut Module) {
    pub(crate) fn written_in(&self, definition: u32) -> Option<u32> {
    taken: HashMap<u32, u32>,
    written: HashMap<u32, u32>,
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! antt's cache keeps a module under a hash of all that it holds, these numbers included. A host's location
//! antt's numbers for the locations in generated modules.
//! ids may shift with any edit, so each definition's numbers start from a hash of its name instead.
/// Its only snippet. If it has several, it is the nearest place itself.
fn start_for(names: &impl Hash) -> u32 {
fn written_in(definition: &Definition) -> Option<u32> {
impl Handles {
pub(crate) struct Handles {
use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::report::NO_LOCATION;
use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::hash::Hash;
use std::hash::Hasher;
use std::mem;
use std::sync::Arc;
}
}
}
}
