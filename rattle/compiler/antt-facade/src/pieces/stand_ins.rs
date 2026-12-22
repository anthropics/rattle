















                all.extend(lines);
                let (all, users) = wanted.entry(module.imports[path].clone()).or_default();
                module.imports.insert(path, name.clone());
                users.push((index, path.clone()));
            continue;
            continue;
            for (path, lines) in cited_alone(module, homes) {
            if let Source::Module(module) = &mut libraries[index].source {
            libraries[index].sees.insert(name.clone());
            None => _ = found.remove(path),
            Some((home, level)) => lines.push((home.clone(), item.clone(), level)),
            }
            }
        added.push((first, libraries[first].beside(name, lines)));
        for (index, path) in users {
        if let Source::Module(module) = &library.source {
        let all = homes.of(&layered).map_or(0, |it| it.count());
        let is_kept = |item: &str| homes.of(&layered).is_some_and(|it| it.would_keep(item));
        let lines = Pieces::passing_on(lines.into_iter().collect());
        let name = stand_in_for(&layered);
        let Some(&(first, _)) = users.first().filter(|_| lines.len() * CHECKING_PER_READING < all) else {
        let Some(lines) = found.get_mut(path) else {
        libraries.insert(index, stand_in);
        match homes.of(&module.imports[path]).and_then(|it| it.home_of(item)) {
        return found;
        return None;
        tables.push(table_of(&name, lines.iter(), is_kept));
        || lines.map(|it| &it.0).chain(&module.opened).any(|it| it == path)
        || module.authors_imports.location_id(path).is_some()
        || module.snippets().iter().any(|it| names_it(&it.text))
        }
        }
        }
        };
        };
    // antt mounts nothing at a library's own name.
    // Definitions mostly share one copy of a citation.
    added.sort_by_key(|it| it.0);
    for (index, library) in libraries.iter().enumerate() {
    for (index, stand_in) in added.into_iter().rev() {
    for (layered, (lines, users)) in wanted {
    for (path, item, _) in cited.filter(|it| seen.insert(ptr::from_ref(*it))) {
    format!("{layered}{LAYERS}{LAYERS}")
    found
    found.retain(|path, _| !may_be_named(module, path));
    if found.is_empty() {
    if module.has_level || !module.definitions.is_empty() || imports.all(|it| homes.of(it).is_none()) {
    let (mut added, mut tables) = (Vec::new(), Vec::new());
    let (own_name, has_cases) = (names.join(JOINER), |text: &str| text.contains('↦'));
    let cited = module.definitions.iter().flat_map(Definition::cited);
    let end = names[names.len().saturating_sub(if is_used { 1 } else { 2 })..].join(".");
    let is_used = module.used.contains(path);
    let layered = module.imports.iter().filter(|it| homes.of(it.1).is_some());
    let lines = lines.chain(&module.unfolded).chain(&module.passed_on);
    let lines = module.instance.iter().chain(&module.greater_number);
    let lines = Pieces::new(BTreeMap::new(), module).passed_on;
    let mut found = BTreeMap::from_iter(layered.map(|it| (it.0, Vec::new())));
    let mut imports = module.imports.values();
    let mut seen = HashSet::new();
    let mut wanted = BTreeMap::<String, (BTreeSet<PassedOn>, Vec<(usize, Path)>)>::new();
    let names = path.names();
    let names_it = |text: &str| words.iter().any(|it| text.contains(it)) || is_used && has_cases(text);
    let words = [end.as_str(), &own_name, "«"];
    library.strip_suffix(LAYERS)?.strip_suffix(LAYERS)
    names.len() < 2
    Some(Pieces::passing_on(lines.iter().map(|it| homes.follow(it)).collect()))
    tables
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! antt reads the row for a module's own item when it is needed, but all the rows that pass items on when the
//! items that are cited, and is mounted at its path. Messages then name those items as they would otherwise.
//! Lets generated modules cite an interface's layered module without opening it.
//! module is opened. A layered module has only those. So a small module stands in for it, which passes on the
/// A module that only passes items on takes them from where they are declared. Its other lines, an author's
/// antt takes about this many times as long to check a line that passes an item on as to read its row.
/// imports among them, serve only definitions.
/// Returns their lines in antt's form.
/// The layered modules that it needs for nothing but to cite their items, each with the lines for those.
/// The module that this library stands in for, if any.
/// Whether a snippet or a line may name the module, or antt looks through it for a snippet with cases.
const CHECKING_PER_READING: usize = 10;
fn cited_alone<'a>(module: &'a Module, homes: &Homes) -> BTreeMap<&'a Path, Vec<PassedOn>> {
fn may_be_named(module: &Module, path: &Path) -> bool {
fn stand_in_for(layered: &str) -> String {
pub(crate) fn add_stand_ins(libraries: &mut Vec<Library>, homes: &Homes) -> Vec<Vec<u8>> {
pub(crate) fn pass_on_directly(module: &Module, homes: &Homes) -> Option<Pieces> {
pub(crate) fn stands_in_for(library: &str) -> Option<&str> {
use crate::library::Library;
use crate::library::Source;
use crate::module::Definition;
use crate::module::Module;
use crate::pieces::homes::Homes;
use crate::pieces::homes::table_of;
use crate::pieces::layers::LAYERS;
use crate::pieces::PassedOn;
use crate::pieces::Pieces;
use crate::project::JOINER;
use crate::project::Path;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::ptr;
}
}
}
}
}
}
