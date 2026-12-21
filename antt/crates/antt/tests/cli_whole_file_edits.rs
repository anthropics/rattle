// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits of whole FILES of a library: a module's file removed or renamed, with its parent's `mod` line or without, a
//! module `M.S` added where `M` declares a type `S`, two files' texts exchanged. After each, `antt check DIR` over the cache as it stood before the edit must say what
//! `antt check --no-cache DIR` says. `incremental_oracle.rs` edits inside one file and never adds or removes one.

mod common;

use common::num_before;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The output that must match with and without the cache.
#[derive(Debug, PartialEq, Eq)]
struct Said {
    exit: Option<i32>,
    /// by module file: declarations admitted, rejected, with holes
    modules: BTreeMap<String, (usize, usize, usize)>,
    /// the library's modules, declarations admitted, declarations not admitted
    library: (usize, usize, usize),
    /// the other unindented lines but notes: the errors
    errors: BTreeSet<String>,
}

/// What `antt check` says of the library in `dir`, and how many modules it loaded from the cache.
fn check(dir: &Path, cache: Option<&Path>) -> (Said, usize) {
    let mut antt = Command::new(common::antt_program());
    antt.current_dir(dir)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg("check");
    match cache {
        Some(c) => antt.env("ANTT_CACHE_DIR", c),
        None => antt.arg("--no-cache"),
    };
    let out = antt.arg(".").output().expect("antt runs");
    let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    let mut said = Said {
        exit: out.status.code(),
        modules: BTreeMap::new(),
        library: (0, 0, 0),
        errors: BTreeSet::new(),
    };
    let mut loaded = 0;
    for line in text.lines() {
        let counted = |what: &str| num_before(line, what).unwrap_or(0);
        if line.contains(": library `") {
            loaded = counted(" unchanged, loaded from the cache");
            said.library = (
                counted(" module(s)"),
                counted(" declaration(s) admitted"),
                counted(" not"),
            );
        } else if let Some((file, rest)) = line.split_once(".antt: ")
            && rest.contains(" declaration(s) admitted")
        {
            // (a cached module prints no rejected or hole count: it has neither)
            let counts = (
                counted(" declaration(s) admitted"),
                counted(" rejected"),
                counted(" with holes"),
            );
            said.modules.insert(file.to_string(), counts);
        } else if line.contains(" checked together: ") {
            // (the run's own line: the one library's counts again, and the seconds)
        } else if !line.starts_with(' ') && !line.contains(": note: ") && !line.is_empty() {
            said.errors.insert(line.to_string());
        }
    }
    (said, loaded)
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a directory");
    for entry in std::fs::read_dir(from).expect("a directory to read") {
        let entry = entry.expect("an entry");
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        if src.is_dir() {
            copy_dir(&src, &dst);
        } else {
            std::fs::copy(&src, &dst).expect("a file copied");
        }
    }
}

#[derive(Clone, Debug)]
enum Edit {
    /// the file, and its parent's `mod` line
    Removed(String),
    /// the file, and the name on its parent's `mod` line
    Renamed(String),
    /// the file alone: its parent's `mod` line is left and names no file
    RemovedAlone(String),
    /// the file alone: its parent's `mod` line names no file, and no line names the file
    RenamedAlone(String),
    /// a module `M.S` where module `M` declares a data type or a record `S`
    AddedBeside(String),
    Exchanged(String, String),
}

/// The module files under `src`, relative to it, sorted.
fn modules_of(src: &Path) -> Vec<String> {
    fn walk(dir: &Path, src: &Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).expect("a directory to read") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(&path, src, out);
            } else if path.extension().is_some_and(|e| e == "antt") {
                let rel = path.strip_prefix(src).expect("under src");
                out.push(rel.to_str().expect("a name in UTF-8").to_string());
            }
        }
    }
    let mut out = Vec::new();
    walk(src, src, &mut out);
    out.sort();
    out
}

fn edits_of(src: &Path) -> Vec<Edit> {
    let files = modules_of(src);
    let mut edits = Vec::new();
    for f in &files {
        edits.push(Edit::Removed(f.clone()));
        edits.push(Edit::Renamed(f.clone()));
        edits.push(Edit::RemovedAlone(f.clone()));
        edits.push(Edit::RenamedAlone(f.clone()));
        let text = std::fs::read_to_string(src.join(f)).expect("a module's text");
        for line in text.lines() {
            let line = line.strip_prefix("pub ").unwrap_or(line);
            let declared = (line.strip_prefix("data ")).or_else(|| line.strip_prefix("record "));
            if let Some(name) = declared.and_then(|rest| rest.split(' ').next()) {
                let module = f.strip_suffix(".antt").expect("a module file");
                edits.push(Edit::AddedBeside(format!("{module}/{name}.antt")));
            }
        }
    }
    for pair in files.windows(2) {
        edits.push(Edit::Exchanged(pair[0].clone(), pair[1].clone()));
