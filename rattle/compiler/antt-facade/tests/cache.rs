// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an edit leaves alone in antt's cache.

use std::collections::BTreeMap;
use std::path::PathBuf;

use antt_facade::Fields;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Term;

/// Enough definitions for the module to be divided.
const COUNT: u32 = 256;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

/// Defines `n7 : ℕ = 7` and so on, after `first`. Location ids count up, as a host's do.
fn check(first: &[(&str, &str)], cache: &std::path::Path) -> Report {
    let mut module = Module::default();
    let numbers = (0..COUNT).map(|it| (format!("n{it}"), it.to_string()));
    let first = first.iter().map(|it| (it.0.to_string(), it.1.to_string()));
    for (index, (name, text)) in (0..).zip(first.chain(numbers)) {
        let natural = Term::global(path(&["Prim", "Native", "Nat"]), "ℕ");
        let body = Term::snippet(&text, 0, 2 * index, "");
        module.withhold(2 * index, "hidden");
        module.define(&name, natural, body, false, 2 * index + 1);
    }

    let mut project = Project::default();
    project.add_module(&path(&["Own"]), module);
    antt_facade::check(project, cache.to_str().unwrap(), 4)
}

fn cache(test: &str) -> PathBuf {
    std::env::temp_dir().join(format!("antt-facade-{}-{test}", std::process::id()))
}

fn pieces_in(cache: &std::path::Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let files = std::fs::read_dir(cache).unwrap();
    let paths = files.map(|it| it.unwrap().path());
    let pieces = paths.filter(|it| it.to_str().unwrap().contains("Own.piece'"));
    BTreeMap::from_iter(pieces.map(|it| (it.clone(), std::fs::read(it).unwrap())))
}

#[test]
fn a_new_definition_changes_only_its_own_piece() {
    let cache = cache("new");
    assert!(check(&[], &cache).is_accepted());
    let before = pieces_in(&cache);
    assert!(check(&[("new", "0")], &cache).is_accepted());
    let after = pieces_in(&cache);

    assert!(before.len() > 1);
    let changed = after.iter().filter(|it| before.get(it.0) != Some(it.1));
    assert_eq!(changed.count(), 1);
}

#[test]
fn an_error_has_the_location_id_of_this_check() {
