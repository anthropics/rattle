









                .to_string(),
                entry.file_name().to_string_lossy().into_owned(),
                entry.path(),
                folders.push(path);
                found.insert(name, std::fs::read(&path).expect("a checked file"));
            "antt admitted declarations into a new cache, but no `.oantt` file stands in it, so no bytes were compared: has antt changed what it calls its checked files?"
            "over the cache: {warm:?}\n    with --no-cache: {scratch:?}\n    into a new cache: {anew:?}"
            "the old cache's file is not the new cache's: {other:?}"
            "the project does not check before the edit: {:?}",
            "the text that goes does not stand once in {module}"
            );
            .expect("a folder of the cache")
            .flatten()
            cold.2
            if path.is_dir() {
            let (path, name) = (
            let why = run(case, under, &root.join(n.to_string())).err()?;
            n.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            Some(format!("{}:\n    {why}", case.name))
            }
            } else if name.ends_with(".oantt") && !name.ends_with(".decls.oantt") {
        "{} of {} cases:\n{}",
        &'static [&'static str],
        &'static [&'static str],
        &'static str,
        (None, _) => dir.join(format!("src/{file}.antt")),
        (Some(path), false) => dir.join(format!("{path}.antt")),
        (Some(path), true) => dir.join(path),
        )),
        ));
        ));
        ));
        );
        .arg("check")
        .args(flags);
        .collect();
        .collect();
        .collect();
        .collect();
        .env_remove("ANTT_CACHE_DEBUG")
        .filter(is_an_error)
        .filter(|(_, (case, _))| case.name.contains(&words))
        .filter(|(name, bytes)| kept.get(*name) != Some(*bytes))
        .filter_map(|(n, (case, under))| {
        .join(format!("antt-test-{tag}-{}", std::process::id()));
        .lines()
        .map(str::to_string)
        .map(|(name, _)| name)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        [" module(s)", " declaration(s) admitted", " not"].map(|what| num_before(summary, what));
        at("Lib"),
        cases.len(),
        check(dir, None, under.flags),
        check(dir, Some(&new), under.flags),
        check(dir, Some(&old), under.flags),
        failed.is_empty(),
        failed.join("\n")
        failed.len(),
        false => Err(format!(
        false => r#"{"name":"t"}"#,
        flags: &[],
        for entry in std::fs::read_dir(&folder)
        goes.concat(),
        let (_, at, column, rest) = (parts.next(), parts.next(), parts.next(), parts.next());
        let mut parts = line.splitn(4, ':');
        let named = format!(r#"{{"name":"{name}","src":"."}}"#);
        let number = |n: Option<&str>| {
        None => antt.arg("--no-cache"),
        number(at) && number(column) && rest.is_some_and(|rest| !rest.starts_with(" note"))
        project: None,
        return Err(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        Some(cache) => antt.env("ANTT_CACHE_DIR", cache),
        std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
        std::fs::read_to_string(at(module)).expect("its text"),
        std::fs::write(path, text).expect("a file");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
        top.map(|module| format!("pub mod {module}\n")).collect(),
        true => Ok(()),
        true => r#"{"name":"t","mounts":{"dep":"dep"}}"#,
        write(at(module), text.concat());
        write(dir.join(folder).join("antt-project.json"), named);
        {
        }
        })
        };
    (out.status.code(), counts, errors)
    ),
    );
    );
    );
    );
    // (`FILE:LINE:COLUMN: KIND: …`, but for the notes)
    // (or nothing would be compared: if antt gave its checked files another suffix, say)
    // (the projects that the cases mount)
    /// each module with its text, in pieces. A module of the library `t` by its path under `src`; a name that begins with `@` is a path
    /// flags of every `antt check` of the case
    /// from the project's root, for the second library's files. `src/Lib.antt` is made of the names that have no `/`
    /// once) and the text that comes
    /// the file that is edited (a module, named as in `files`; `Lib`; or `@antt-project.json`), the text that goes (it stands there
    /// the project file, where it is not one of the two that `Case::two_libraries` chooses between
    /// the project has a library `dep` too, on which `t` depends
    antt.current_dir(dir)
    assert!(
    assert!(!cases.is_empty(), "no case's name holds {words:?}");
    cases: impl Iterator<Item = (&'c Case, &'c Under)>,
    errors.sort();
    for (folder, name) in [("dep", "dep"), ("x", "X")] {
    for (module, text) in case.files {
    found
    if cold.0 != Some(0) {
    if fresh.is_empty() && anew.1[1].is_some_and(|admitted| admitted > 0) {
    if text.matches(&goes).count() != 1 {
    if warm != scratch || anew != scratch {
    let (kept, fresh) = (checked_files(&old), checked_files(&new));
    let (module, goes, comes) = case.edit;
    let (old, new) = (dir.join("cache"), dir.join("cache-new"));
    let (text, goes) = (
    let (warm, scratch, anew) = (
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let at = |file: &str| match (file.strip_prefix('@'), file.ends_with(".json")) {
    let cases: Vec<(usize, (&Case, &Under))> = (cases.enumerate())
    let cold = check(dir, Some(&old), under.flags);
    let counts =
    let failed: Vec<String> = (cases.iter())
    let is_an_error = |line: &&str| {
    let mut antt = Command::new(super::antt_program());
    let mut errors: Vec<String> = said
    let mut folders = vec![cache.to_path_buf()];
    let mut found = BTreeMap::new();
    let other: Vec<&String> = (fresh.iter())
    let out = antt.arg(".").output().expect("antt runs");
    let project = under.project.unwrap_or(match case.two_libraries {
    let root = option_env!("CARGO_TARGET_TMPDIR")
    let said =
    let summary = said.rsplit("checked together:").next().unwrap_or_default();
    let top = case.files.iter().map(|(module, _)| *module);
    let top = top.filter(|module| !module.contains('/') && !module.starts_with('@'));
    let words = std::env::var(only).unwrap_or_default();
    let write = |path: PathBuf, text: String| {
    match cache {
    match other.is_empty() {
    only: &str,
    pub const PLAIN: Under = Under {
    pub edit: (
    pub files: &'static [(&'static str, &'static [&'static str])],
    pub flags: &'static [&'static str],
    pub name: &'static str,
    pub project: Option<&'static str>,
    pub two_libraries: bool,
    tag: &str,
    while let Some(folder) = folders.pop() {
    write(
    write(at(module), text.replacen(&goes, &comes.concat(), 1));
    write(dir.join("antt-project.json"), project.to_string());
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
    };
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `--no-cache`, and into a new, empty cache. The three must tell the same (the exit status, the counts, the errors), and each module's
//! checked file must hold the same bytes in the old cache as in the new one. A note on an accepted declaration shows in the bytes alone.
//! Each case is a small project. It is checked into a cache. One file is edited. Then it is checked three ways: over that cache, with
//! Small projects in which ONE file is edited, and what a check over the old cache must then tell.
/// `antt check` of the project in `dir`: over the cache `cache`, or with `--no-cache`.
/// environment variable that `only` names, where it is set, picks the cases whose names hold its words.
/// run.)
/// Runs the cases, each in a folder of its own under one that `tag` names, and fails with the list of those that fail. The
/// The checked files under `cache`, each by its name. (`<module>.decls.oantt` holds a module's saved records, which gather from run to
/// What a case is run under, beside its texts.
/// What a run tells: its exit status; how many modules, and declarations admitted and not; its errors, sorted.
/// Why the case fails, if it does.
fn check(dir: &Path, cache: Option<&Path>, flags: &[&str]) -> Told {
fn checked_files(cache: &Path) -> BTreeMap<String, Vec<u8>> {
fn run(case: &Case, under: &Under, dir: &Path) -> Result<(), String> {
impl Under {
pub fn all_tell_the_same<'c>(
pub struct Case {
pub struct Under {
type Told = (Option<i32>, [Option<usize>; 3], Vec<String>);
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use super::num_before;
}
}
}
}
}
}
}
