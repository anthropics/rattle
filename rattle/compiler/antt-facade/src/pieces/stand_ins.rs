// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets generated modules cite an interface's layered module without opening it.
//!
//! antt reads the row for a module's own item when it is needed, but all the rows that pass items on when the
//! module is opened. A layered module has only those. So a small module stands in for it, which passes on the
//! items that are cited, and is mounted at its path. Messages then name those items as they would otherwise.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::ptr;

use crate::library::Library;
use crate::library::Source;
use crate::module::Definition;
use crate::module::Module;
use crate::pieces::PassedOn;
use crate::pieces::Pieces;
use crate::pieces::homes::Homes;
use crate::pieces::homes::table_of;
use crate::pieces::layers::LAYERS;
use crate::project::JOINER;
use crate::project::Path;

/// antt takes about this many times as long to check a line that passes an item on as to read its row.
const CHECKING_PER_READING: usize = 10;

fn stand_in_for(layered: &str) -> String {
    format!("{layered}{LAYERS}{LAYERS}")
}

/// The module that this library stands in for, if any.
pub(crate) fn stands_in_for(library: &str) -> Option<&str> {
    library.strip_suffix(LAYERS)?.strip_suffix(LAYERS)
}

/// Returns their lines in antt's form.
pub(crate) fn add_stand_ins(libraries: &mut Vec<Library>, homes: &Homes) -> Vec<Vec<u8>> {
    let mut wanted = BTreeMap::<String, (BTreeSet<PassedOn>, Vec<(usize, Path)>)>::new();
    for (index, library) in libraries.iter().enumerate() {
        if let Source::Module(module) = &library.source {
            for (path, lines) in cited_alone(module, homes) {
                let (all, users) = wanted.entry(module.imports[path].clone()).or_default();
                all.extend(lines);
                users.push((index, path.clone()));
            }
        }
    }

    let (mut added, mut tables) = (Vec::new(), Vec::new());
    for (layered, (lines, users)) in wanted {
        let all = homes.of(&layered).map_or(0, |it| it.count());
        let Some(&(first, _)) = users.first().filter(|_| lines.len() * CHECKING_PER_READING < all) else {
            continue;
        };

        let name = stand_in_for(&layered);
        for (index, path) in users {
            libraries[index].sees.insert(name.clone());
            if let Source::Module(module) = &mut libraries[index].source {
                module.imports.insert(path, name.clone());
            }
        }
        let is_kept = |item: &str| homes.of(&layered).is_some_and(|it| it.would_keep(item));
