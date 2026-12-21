// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small projects in which ONE file is edited, and what a check over the old cache must then tell.
//!
//! Each case is a small project. It is checked into a cache. One file is edited. Then it is checked three ways: over that cache, with
//! `--no-cache`, and into a new, empty cache. The three must tell the same (the exit status, the counts, the errors), and each module's
//! checked file must hold the same bytes in the old cache as in the new one. A note on an accepted declaration shows in the bytes alone.

use super::num_before;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Case {
    pub name: &'static str,
    /// each module with its text, in pieces. A module of the library `t` by its path under `src`; a name that begins with `@` is a path
    /// from the project's root, for the second library's files. `src/Lib.antt` is made of the names that have no `/`
    pub files: &'static [(&'static str, &'static [&'static str])],
    /// the file that is edited (a module, named as in `files`; `Lib`; or `@antt-project.json`), the text that goes (it stands there
    /// once) and the text that comes
    pub edit: (
        &'static str,
        &'static [&'static str],
        &'static [&'static str],
    ),
    /// the project has a library `dep` too, on which `t` depends
    pub two_libraries: bool,
}

/// What a case is run under, beside its texts.
pub struct Under {
    /// the project file, where it is not one of the two that `Case::two_libraries` chooses between
    pub project: Option<&'static str>,
    /// flags of every `antt check` of the case
    pub flags: &'static [&'static str],
}

impl Under {
    pub const PLAIN: Under = Under {
        project: None,
        flags: &[],
    };
}

/// What a run tells: its exit status; how many modules, and declarations admitted and not; its errors, sorted.
type Told = (Option<i32>, [Option<usize>; 3], Vec<String>);

/// `antt check` of the project in `dir`: over the cache `cache`, or with `--no-cache`.
fn check(dir: &Path, cache: Option<&Path>, flags: &[&str]) -> Told {
    let mut antt = Command::new(super::antt_program());
    antt.current_dir(dir)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg("check")
        .args(flags);
    match cache {
        Some(cache) => antt.env("ANTT_CACHE_DIR", cache),
        None => antt.arg("--no-cache"),
    };
    let out = antt.arg(".").output().expect("antt runs");
    let said =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    let summary = said.rsplit("checked together:").next().unwrap_or_default();
    let counts =
        [" module(s)", " declaration(s) admitted", " not"].map(|what| num_before(summary, what));
    // (`FILE:LINE:COLUMN: KIND: …`, but for the notes)
    let is_an_error = |line: &&str| {
        let mut parts = line.splitn(4, ':');
        let (_, at, column, rest) = (parts.next(), parts.next(), parts.next(), parts.next());
        let number = |n: Option<&str>| {
            n.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        };
        number(at) && number(column) && rest.is_some_and(|rest| !rest.starts_with(" note"))
    };
    let mut errors: Vec<String> = said
        .lines()
        .filter(is_an_error)
        .map(str::to_string)
        .collect();
    errors.sort();
    (out.status.code(), counts, errors)
}

/// The checked files under `cache`, each by its name. (`<module>.decls.oantt` holds a module's saved records, which gather from run to
/// run.)
fn checked_files(cache: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut folders = vec![cache.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder)
            .expect("a folder of the cache")
            .flatten()
        {
            let (path, name) = (
                entry.path(),
                entry.file_name().to_string_lossy().into_owned(),
            );
            if path.is_dir() {
                folders.push(path);
            } else if name.ends_with(".oantt") && !name.ends_with(".decls.oantt") {
                found.insert(name, std::fs::read(&path).expect("a checked file"));
            }
        }
    }
    found
}

/// Why the case fails, if it does.
fn run(case: &Case, under: &Under, dir: &Path) -> Result<(), String> {
