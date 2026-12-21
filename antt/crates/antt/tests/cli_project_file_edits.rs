












                    other.deps.retain(|d| *d != l.name);
                "without {what}:\n  fresh:  {fresh:?}\n  cached: {cached:?}"
                counted(" declaration(s) admitted"),
                counted(" declaration(s) admitted"),
                counted(" module(s)"),
                counted(" not"),
                counted(" rejected"),
                counted(" with holes"),
                false => format!(",{}", mounts(&l.deps, "../")),
                for other in &mut without.libraries {
                let gone = fewer.remove(j);
                let gone = without.libraries[i].deps.remove(j);
                let mut fewer = natives.clone();
                let mut without = self.clone();
                let mut without = self.clone();
                let mut without = self.clone();
                library("aside", &[]),
                library("early", &[]),
                library("home", &["mid", "aside", "early", "late"]),
                library("late", &[]),
                library("mid", &["early", "late"]),
                out.push((format!("the key deps of {}", l.name), without));
                out.push((format!("{gone} of native-extensions"), without));
                out.push((format!("{gone} of the deps of {}", l.name), without));
                out.push((format!("{}, with its name in every deps", l.name), without));
                true => String::new(),
                without.libraries[i].deps.clear();
                without.natives = Some(fewer);
                }
            "",
            && rest.contains(" declaration(s) admitted")
            ));
            );
            );
            // (a cached module prints no rejected or hole count: it has neither)
            // (its own part of the line: what follows tells of its dependencies' modules)
            // (where another library still mounts it, it is checked all the same)
            ],
            copy_dir(&src, &dst);
            deps: deps.to_vec(),
            differ.push(format!(
            for j in 0..l.deps.len() {
            for j in 0..natives.len() {
            format!("\"mounts\":{{{}}}", each.join(","))
            format!("\"name\":\"all\",{natives}{}", mounts(&all, "")),
            if l.deps.len() > 1 {
            if self.libraries.iter().any(|o| o.deps.contains(&l.name)) {
            let counts = (
            let deps = match l.deps.is_empty() {
            let each: Vec<String> = (names.iter().map(|n| format!("{n:?}:\"{up}{n}\""))).collect();
            let file = tree.join(folder).join("antt-project.json");
            let mut without = self.clone();
            let mut without = self.clone();
            let name = rest.split('`').next().unwrap_or_default();
            let own = rest.split(", with ").next().unwrap_or_default();
            let taken = num_before(own, " unchanged, loaded from the cache").unwrap_or(0);
            libraries: vec![
            loaded.insert(name.to_string(), taken);
            name,
            natives: Some(vec!["nat"]),
            out.push(("the key native-extensions".to_string(), without));
            out.push((format!("the entry of {}", l.name), without.clone()));
            said.errors.insert(line.to_string());
            said.modules.insert(file.to_string(), counts);
            said.run = (
            std::fs::copy(&src, &dst).expect("a file copied");
            std::fs::write(file, format!("{{{keys}}}")).expect("a project file");
            without.libraries.remove(i);
            without.natives = None;
            write(l.name, format!("\"name\":{:?},\"src\":\".\"{deps}", l.name));
            }
            }
            }
            }
            };
        "a check over the old cache and a check with --no-cache differ:\n{}",
        "abbrev a : Type 1\na = early.A.y\n\nabbrev b : Type 1\nb = late.Z.v\n",
        "abbrev e : Type 1\ne = aside.S.w\n",
        "after only {home_from_cache} of {} edits does the library home take a module from the cache; expected 10 or more",
        "after only {refused} of {} edits is a module refused; expected 10 or more",
        "from aside.S use w\n\nabbrev e : Type 1\ne = w\n",
        "from early.A use y\nfrom late.Z use v\n\nabbrev a : Type 1\na = y\n\nabbrev b : Type 1\nb = v\n",
        "from early.A use y\nfrom late.Z use v\n\nabbrev pub first : Type 1\nfirst = y\n\nabbrev pub second : Type 1\nsecond = v\n",
        "from early.A use y\nfrom late.Z use v\nfrom mid.M use first, second\n\nabbrev a : Type 1\na = y\n\nabbrev b : Type 1\nb = v\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
        "from home.Numbers use N, k\n\nj : N\nj = k\n",
        "from mid.M use first, second\n\nabbrev a : Type 1\na = early.A.y\n\nabbrev b : Type 1\nb = late.Z.v\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
        "from mid.M use first, second\n\nabbrev c : Type 1\nc = first\n\nabbrev d : Type 1\nd = second\n",
        "from mid.Passes use y, v\n\nabbrev a : Type 1\na = y\n\nabbrev b : Type 1\nb = v\n",
        "from Prim.Native.Nat use ℕ, ◌+◌\n\nabbrev pub N : Type 0\nN = ℕ\n\npub k : N\nk = 2 + 3\n",
        "home/Aside.antt",
        "home/AsideByPath.antt",
        "home/ByLine.antt",
        "home/ByLineBesideMid.antt",
        "home/ByPath.antt",
        "home/ByPathBesideMid.antt",
        "home/Lib.antt",
        "home/Numbers.antt",
        "home/NumbersByPath.antt",
        "home/NumbersImported.antt",
        "home/PassedByMid.antt",
        "home/ThroughMid.antt",
        "k : Type 0\nk = Prim.Native.Nat.ℕ\n",
        "mid/M.antt",
        "mid/Passes.antt",
        "mod ByLine\nmod ByLineBesideMid\nmod ByPath\nmod ByPathBesideMid\nmod ThroughMid\nmod PassedByMid\nmod Aside\nmod AsideByPath\nmod Numbers\nmod NumbersByPath\nmod NumbersImported\n",
        "pub from early.A use y\npub from late.Z use v\n",
        "the modules taken from the cache with nothing edited: {loaded:?}"
        );
        .arg("check");
        .env_remove("ANTT_CACHE_DEBUG")
        .join(format!("antt-project-file-edits-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, PathBuf::from)
        // (exit status 1: the project file is read, and a module is refused)
        copy_dir(&cold, &warm);
        differ.is_empty(),
        differ.join("\n")
        edits.len()
        edits.len()
        errors: BTreeSet::new(),
        exit: out.status.code(),
        FILES.len(),
        for (i, l) in self.libraries.iter().enumerate() {
        for l in &self.libraries {
        home_from_cache += usize::from(loaded.get("home").is_some_and(|n| *n > 0));
        home_from_cache >= 10,
        if fresh != cached {
        if let Some((_, rest)) = line.split_once(": library `") {
        if let Some(natives) = &self.natives {
        if src.is_dir() {
        let (cached, loaded) = check(&tree, Some(&warm));
        let (fresh, _) = check(&tree, None);
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        let _ = std::fs::remove_dir_all(&warm);
        let all: Vec<&str> = self.libraries.iter().map(|l| l.name).collect();
        let counted = |what: &str| num_before(line, what).unwrap_or(0);
        let entry = entry.expect("an entry");
        let library = |name, deps: &[&'static str]| Library {
        let mounts = |names: &[&str], up: &str| {
        let mut out = Vec::new();
        let natives = natives.map_or(String::new(), |n| format!("\"native-extensions\":{n:?},"));
        let natives = self.natives.as_ref();
        let path = tree.join(file);
        let write = |folder: &str, keys: String| {
        loaded.values().sum::<usize>(),
        modules: BTreeMap::new(),
        None => antt.arg("--no-cache"),
        out
        Project {
        project.write(&tree);
        refused += usize::from(fresh.exit == Some(1));
        refused >= 10,
        run: (0, 0, 0),
        Some(c) => antt.env("ANTT_CACHE_DIR", c),
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder made");
        std::fs::write(path, text).expect("a module written");
        whole.write(&tree);
        write(
        {
        }
        }
        }
        }
        }
        }
        }
        } else if !line.starts_with(' ') && !line.contains(": note: ") && !line.is_empty() {
        } else if let Some((file, rest)) = line.split_once(".antt: ")
        } else if line.contains(" checked together: ") {
        } else {
        };
        };
        };
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("aside/Lib.antt", "pub mod S\n"),
    ("aside/S.antt", "abbrev pub w : Type 1\nw = Type 0\n"),
    ("early/A.antt", "abbrev pub y : Type 1\ny = Type 0\n"),
    ("early/Lib.antt", "pub mod A\n"),
    ("late/Lib.antt", "pub mod Z\n"),
    ("late/Z.antt", "abbrev pub v : Type 1\nv = Type 0\n"),
    ("mid/Lib.antt", "pub mod M\npub mod Passes\n"),
    ("src/Lib.antt", ""),
    (said, loaded)
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    );
    );
    );
    // (so that the test cannot pass because no edit gets a module refused, or because `home`, whose modules are the ones at stake, never
    // (with nothing edited, every module comes from the cache)
    // takes one from the cache)
    /// `home` depends on every other library. It reaches `early` and `late` through `mid` too, so with either off its own `deps` what it reaches
    /// `None`: the file has no `native-extensions` key
    /// by module file: declarations admitted, rejected, with holes
    /// empty: the file has no `mounts` key
    /// has not moved, only what it may name. `early` sorts before `home` and `late` after it, because another fault of the cache showed only in a
    /// reader whose name sorts after the modules that it names (`fixtures/surface/libraries/incr/README.md`).
    /// the other unindented lines but notes: the errors
    /// The project after each edit, with what went.
    /// the run's modules, declarations admitted, declarations not admitted
    /// Writes a project file into each library's folder, and into `tree` that of `all`, which mounts them all.
    antt.current_dir(dir)
    assert!(
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(again.exit, Some(0), "the project checks again: {again:?}");
    assert_eq!(before.exit, Some(0), "the project checks: {before:?}");
    deps: Vec<&'static str>,
    errors: BTreeSet<String>,
    exit: Option<i32>,
    fn whole() -> Project {
    fn with_one_thing_out(&self) -> Vec<(String, Project)> {
    fn write(&self, tree: &Path) {
    for (file, text) in FILES {
    for (what, project) in &edits {
    for entry in std::fs::read_dir(from).expect("a directory to read") {
    for line in text.lines() {
    let (again, loaded) = check(&tree, Some(&cold));
    let (before, _) = check(&tree, Some(&cold));
    let (mut differ, mut refused, mut home_from_cache) = (Vec::new(), 0, 0);
    let (tree, cold, warm) = (base.join("tree"), base.join("cold"), base.join("warm"));
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let base = option_env!("CARGO_TARGET_TMPDIR")
    let edits = whole.with_one_thing_out();
    let mut antt = Command::new(common::antt_program());
    let mut loaded = BTreeMap::new();
    let mut said = Said {
    let out = antt.arg(".").output().expect("antt runs");
    let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    let whole = Project::whole();
    libraries: Vec<Library>,
    match cache {
    modules: BTreeMap<String, (usize, usize, usize)>,
    name: &'static str,
    natives: Option<Vec<&'static str>>,
    run: (usize, usize, usize),
    std::fs::create_dir_all(to).expect("a directory");
    whole.write(&tree);
    }
    }
    }
    }
    }
    }
    }
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Debug, PartialEq, Eq)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (from the `mounts` of the library that mounts them all, and from every `mounts`), a name of `native-extensions`, that whole key. After each,
//! `antt check DIR` over the cache as it stood before the edit must say what `antt check --no-cache DIR` says. No
//! `cli_whole_file_edits.rs` adds and removes modules' files. The keys `name` and `src` stay.
//! Edits of the PROJECT FILES. Things are taken out of them one at a time: one of a library's `mounts`, a whole `mounts` key, a library
//! module's text moves, so no hash of a text sees such an edit. `incremental_oracle.rs` edits inside one module, and
/// `pub use` lines. They name a native extension's items by a line or by a path, or import a module that does.
/// A library's project file. Its folder has its name.
/// library's items by a `use` line, or by a whole path with no line, each with and without a line beside it that
/// reaches the same library through `mid`. They take such items through `mid` alone: as `mid`'s own definitions, or passed on by its
/// The modules, each by its file under the project's folder. Those of `home` lean on the project file in these ways. They name another
/// The output that must match with and without the cache.
/// What `antt check` says of the project in `dir`, and how many of its own modules each library took from the cache.
];
const FILES: &[(&str, &str)] = &[
fn a_check_over_the_cache_says_what_a_fresh_one_says_after_something_leaves_the_project_file() {
fn check(dir: &Path, cache: Option<&Path>) -> (Said, BTreeMap<String, usize>) {
fn copy_dir(from: &Path, to: &Path) {
impl Project {
mod common;
struct Library {
struct Project {
struct Said {
use common::num_before;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
}
