// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits of the PROJECT FILES. Things are taken out of them one at a time: one of a library's `mounts`, a whole `mounts` key, a library
//! (from the `mounts` of the library that mounts them all, and from every `mounts`), a name of `native-extensions`, that whole key. After each,
//! `antt check DIR` over the cache as it stood before the edit must say what `antt check --no-cache DIR` says. No
//! module's text moves, so no hash of a text sees such an edit. `incremental_oracle.rs` edits inside one module, and
//! `cli_whole_file_edits.rs` adds and removes modules' files. The keys `name` and `src` stay.

mod common;

use common::num_before;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// A library's project file. Its folder has its name.
#[derive(Clone)]
struct Library {
    name: &'static str,
    /// empty: the file has no `mounts` key
    deps: Vec<&'static str>,
}

#[derive(Clone)]
struct Project {
    /// `None`: the file has no `native-extensions` key
    natives: Option<Vec<&'static str>>,
    libraries: Vec<Library>,
}

impl Project {
    /// `home` depends on every other library. It reaches `early` and `late` through `mid` too, so with either off its own `deps` what it reaches
    /// has not moved, only what it may name. `early` sorts before `home` and `late` after it, because another fault of the cache showed only in a
    /// reader whose name sorts after the modules that it names (`fixtures/surface/libraries/incr/README.md`).
    fn whole() -> Project {
        let library = |name, deps: &[&'static str]| Library {
            name,
            deps: deps.to_vec(),
        };
        Project {
            natives: Some(vec!["nat"]),
            libraries: vec![
                library("home", &["mid", "aside", "early", "late"]),
                library("mid", &["early", "late"]),
                library("aside", &[]),
                library("early", &[]),
                library("late", &[]),
            ],
        }
    }

    /// Writes a project file into each library's folder, and into `tree` that of `all`, which mounts them all.
    fn write(&self, tree: &Path) {
        let mounts = |names: &[&str], up: &str| {
            let each: Vec<String> = (names.iter().map(|n| format!("{n:?}:\"{up}{n}\""))).collect();
            format!("\"mounts\":{{{}}}", each.join(","))
        };
        let write = |folder: &str, keys: String| {
            let file = tree.join(folder).join("antt-project.json");
            std::fs::write(file, format!("{{{keys}}}")).expect("a project file");
        };
        for l in &self.libraries {
            let deps = match l.deps.is_empty() {
                true => String::new(),
                false => format!(",{}", mounts(&l.deps, "../")),
            };
            write(l.name, format!("\"name\":{:?},\"src\":\".\"{deps}", l.name));
        }
        let natives = self.natives.as_ref();
        let natives = natives.map_or(String::new(), |n| format!("\"native-extensions\":{n:?},"));
        let all: Vec<&str> = self.libraries.iter().map(|l| l.name).collect();
        write(
            "",
            format!("\"name\":\"all\",{natives}{}", mounts(&all, "")),
        );
    }

    /// The project after each edit, with what went.
    fn with_one_thing_out(&self) -> Vec<(String, Project)> {
        let mut out = Vec::new();
        for (i, l) in self.libraries.iter().enumerate() {
            // (where another library still mounts it, it is checked all the same)
            let mut without = self.clone();
            without.libraries.remove(i);
            out.push((format!("the entry of {}", l.name), without.clone()));
            if self.libraries.iter().any(|o| o.deps.contains(&l.name)) {
                for other in &mut without.libraries {
                    other.deps.retain(|d| *d != l.name);
                }
                out.push((format!("{}, with its name in every deps", l.name), without));
            }
            if l.deps.len() > 1 {
                let mut without = self.clone();
                without.libraries[i].deps.clear();
                out.push((format!("the key deps of {}", l.name), without));
            }
            for j in 0..l.deps.len() {
                let mut without = self.clone();
                let gone = without.libraries[i].deps.remove(j);
                out.push((format!("{gone} of the deps of {}", l.name), without));
            }
        }
        if let Some(natives) = &self.natives {
            let mut without = self.clone();
            without.natives = None;
            out.push(("the key native-extensions".to_string(), without));
            for j in 0..natives.len() {
                let mut fewer = natives.clone();
                let gone = fewer.remove(j);
                let mut without = self.clone();
                without.natives = Some(fewer);
                out.push((format!("{gone} of native-extensions"), without));
            }
        }
        out
    }
}

/// The modules, each by its file under the project's folder. Those of `home` lean on the project file in these ways. They name another
/// library's items by a `use` line, or by a whole path with no line, each with and without a line beside it that
/// reaches the same library through `mid`. They take such items through `mid` alone: as `mid`'s own definitions, or passed on by its
/// `pub use` lines. They name a native extension's items by a line or by a path, or import a module that does.
const FILES: &[(&str, &str)] = &[
    ("src/Lib.antt", ""),
    ("early/Lib.antt", "pub mod A\n"),
    ("early/A.antt", "abbrev pub y : Type 1\ny = Type 0\n"),
    ("late/Lib.antt", "pub mod Z\n"),
    ("late/Z.antt", "abbrev pub v : Type 1\nv = Type 0\n"),
    ("aside/Lib.antt", "pub mod S\n"),
    ("aside/S.antt", "abbrev pub w : Type 1\nw = Type 0\n"),
    ("mid/Lib.antt", "pub mod M\npub mod Passes\n"),
    (
        "mid/M.antt",
        "from early.A use y\nfrom late.Z use v\n\nabbrev pub first : Type 1\nfirst = y\n\nabbrev pub second : Type 1\nsecond = v\n",
    ),
    (
        "mid/Passes.antt",
        "pub from early.A use y\npub from late.Z use v\n",
    ),
    (
        "home/Lib.antt",
        "mod ByLine\nmod ByLineBesideMid\nmod ByPath\nmod ByPathBesideMid\nmod ThroughMid\nmod PassedByMid\nmod Aside\nmod AsideByPath\nmod Numbers\nmod NumbersByPath\nmod NumbersImported\n",
    ),
    (
        "home/ByLine.antt",
        "from early.A use y\nfrom late.Z use v\n\nabbrev a : Type 1\na = y\n\nabbrev b : Type 1\nb = v\n",
    ),
    (
        "home/ByLineBesideMid.antt",
        "from early.A use y\nfrom late.Z use v\nfrom mid.M use first, second\n\nabbrev a : Type 1\na = y\n\nabbrev b : Type 1\nb = v\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
    ),
    (
        "home/ByPath.antt",
        "abbrev a : Type 1\na = early.A.y\n\nabbrev b : Type 1\nb = late.Z.v\n",
    ),
    (
        "home/ByPathBesideMid.antt",
        "from mid.M use first, second\n\nabbrev a : Type 1\na = early.A.y\n\nabbrev b : Type 1\nb = late.Z.v\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
    ),
    (
        "home/ThroughMid.antt",
        "from mid.M use first, second\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
