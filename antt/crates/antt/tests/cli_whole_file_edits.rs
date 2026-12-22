











                            "{edit:?}:\n  fresh:  {fresh:?}\n  cached: {cached:?}"
                        ));
                        differ.push(format!(
                    "the fixture checks"
                    apply(edit, &tree.join("src"));
                    at_stake += usize::from(fresh.exit != Some(0));
                    base.join(format!("{shard}/cold")),
                    base.join(format!("{shard}/tree")),
                    base.join(format!("{shard}/warm")),
                    check(&tree, Some(&cold)).0.exit,
                    copy_dir(&cold, &warm);
                    copy_dir(&fixture, &tree);
                    from_cache += usize::from(loaded > 0);
                    if fresh != cached {
                    let (cached, loaded) = check(&tree, Some(&warm));
                    let (fresh, _) = check(&tree, None);
                    let _ = std::fs::remove_dir_all(&tree);
                    let _ = std::fs::remove_dir_all(&warm);
                    Some(0),
                    }
                (differ, at_stake, from_cache)
                );
                );
                assert_eq!(
                copy_dir(&fixture, &tree);
                counted(" declaration(s) admitted"),
                counted(" declaration(s) admitted"),
                counted(" module(s)"),
                counted(" not"),
                counted(" rejected"),
                counted(" with holes"),
                edits.push(Edit::AddedBeside(format!("{module}/{name}.antt")));
                for edit in edits.iter().skip(shard).step_by(THREADS) {
                found += 1;
                let (mut differ, mut at_stake, mut from_cache) = (Vec::new(), 0, 0);
                let (tree, cold, warm) = (
                let module = f.strip_suffix(".antt").expect("a module file");
                let rel = path.strip_prefix(src).expect("under src");
                out.push(rel.to_str().expect("a name in UTF-8").to_string());
                to(mark, name)
                walk(&path, src, out);
                }
            "{}Moved.antt",
            && rest.contains(" declaration(s) admitted")
            );
            );
            .map_or(("", l), |rest| ("pub ", rest));
            .strip_prefix("pub ")
            // (a cached module prints no rejected or hole count: it has neither)
            // (the run's own line: the one library's counts again, and the seconds)
            common::write(path, "abbrev fresh : Type 1\nfresh = Type 0\n").expect("written");
            common::write(src.join(a), tb).expect("written");
            common::write(src.join(b), ta).expect("written");
            copy_dir(&src, &dst);
            f.strip_suffix(".antt").expect("a module file")
            false => Some(l.to_string()),
            if let Some(name) = declared.and_then(|rest| rest.split(' ').next()) {
            if path.is_dir() {
            let (fixture, base, edits) = (fixture.clone(), base.clone(), edits.clone());
            let (ta, tb) = (read(a), read(b));
            let counts = (
            let declared = (line.strip_prefix("data ")).or_else(|| line.strip_prefix("record "));
            let line = line.strip_prefix("pub ").unwrap_or(line);
            let path = entry.expect("an entry").path();
            let path = src.join(f);
            let read = |f: &str| std::fs::read(src.join(f)).expect("read");
            loaded = counted(" unchanged, loaded from the cache");
            mod_line(src, f, |_, _| None);
            mod_line(src, f, |mark, name| Some(format!("{mark}mod {name}Moved")));
            said.errors.insert(line.to_string());
            said.library = (
            said.modules.insert(file.to_string(), counts);
            std::fs::copy(&src, &dst).expect("a file copied");
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder made");
            std::fs::remove_file(src.join(f)).expect("removed");
            std::fs::rename(src.join(f), src.join(moved(f))).expect("renamed");
            std::thread::spawn(move || {
            true => {
            }
            }
            }
            } else if path.extension().is_some_and(|e| e == "antt") {
            })
        "a module was loaded from the cache after only {from_cache} edits"
        "only {at_stake} edits leave the library with an error"
        "only {} edits; expected over 100",
        )
        .arg("check");
        .collect();
        .env_remove("ANTT_CACHE_DEBUG")
        .join(format!("antt-whole-file-edits-{}", std::process::id()));
        .map(|shard| {
        .map_or_else(std::env::temp_dir, PathBuf::from)
        at_stake += n;
        at_stake > 40,
        differ.extend(d);
        Edit::AddedBeside(f) => {
        Edit::Exchanged(a, b) => {
        Edit::Removed(f) => {
        Edit::RemovedAlone(f) => std::fs::remove_file(src.join(f)).expect("removed"),
        Edit::Renamed(f) => {
        Edit::RenamedAlone(f) => std::fs::rename(src.join(f), src.join(moved(f))).expect("renamed"),
        edits.len()
        edits.len() > 100,
        edits.push(Edit::Exchanged(pair[0].clone(), pair[1].clone()));
        edits.push(Edit::Removed(f.clone()));
        edits.push(Edit::RemovedAlone(f.clone()));
        edits.push(Edit::Renamed(f.clone()));
        edits.push(Edit::RenamedAlone(f.clone()));
        errors: BTreeSet::new(),
        exit: out.status.code(),
        for entry in std::fs::read_dir(dir).expect("a directory to read") {
        for line in text.lines() {
        format!(
        from_cache * 2 > edits.len(),
        from_cache += c;
        if line.contains(": library `") {
        if src.is_dir() {
        let (d, n, c) = w.join().expect("a thread of this test");
        let (mark, rest) = l
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        let counted = |what: &str| num_before(line, what).unwrap_or(0);
        let entry = entry.expect("an entry");
        let text = std::fs::read_to_string(src.join(f)).expect("a module's text");
        library: (0, 0, 0),
        match rest.strip_prefix("mod ") == Some(name) {
        modules: BTreeMap::new(),
        None => antt.arg("--no-cache"),
        None => src.join("Lib.antt"),
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr");
        return;
        Some(c) => antt.env("ANTT_CACHE_DIR", c),
        Some(folder) => src.join(folder).with_extension("antt"),
        {
        }
        }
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
        })
    (said, loaded)
    );
    );
    );
    // (or the edit would be the one that leaves the line alone)
    // (so that the test cannot pass because no edit breaks anything, or because the cache is never used)
    /// a module `M.S` where module `M` declares a data type or a record `S`
    /// by module file: declarations admitted, rejected, with holes
    /// the file alone: its parent's `mod` line is left and names no file
    /// the file alone: its parent's `mod` line names no file, and no line names the file
    /// the file, and its parent's `mod` line
    /// the file, and the name on its parent's `mod` line
    /// the library's modules, declarations admitted, declarations not admitted
    /// the other unindented lines but notes: the errors
    AddedBeside(String),
    antt.current_dir(dir)
    assert!(
    assert!(
    assert!(
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    assert_eq!(found, 1, "{f}: the lines `mod {name}` in {parent:?}");
    const THREADS: usize = 8;
    edits
    errors: BTreeSet<String>,
    Exchanged(String, String),
    exit: Option<i32>,
    fn walk(dir: &Path, src: &Path, out: &mut Vec<String>) {
    for entry in std::fs::read_dir(from).expect("a directory to read") {
    for f in &files {
    for line in text.lines() {
    for pair in files.windows(2) {
    for w in workers {
    if f == "Lib.antt" {
    let (mut differ, mut at_stake, mut from_cache) = (Vec::new(), 0, 0);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let base = option_env!("CARGO_TARGET_TMPDIR")
    let edits = edits_of(&fixture.join("src"));
    let files = modules_of(src);
    let fixture =
    let lines = text.lines().filter_map(|l| {
    let module = Path::new(f.strip_suffix(".antt").expect("a module file"));
    let moved = |f: &str| {
    let mut antt = Command::new(common::antt_program());
    let mut edits = Vec::new();
    let mut found = 0;
    let mut loaded = 0;
    let mut out = Vec::new();
    let mut said = Said {
    let name = module.file_name().and_then(|n| n.to_str()).expect("a name");
    let out = antt.arg(".").output().expect("antt runs");
    let parent = match module.parent().filter(|p| *p != Path::new("")) {
    let text = std::fs::read_to_string(&parent).expect("the parent's text");
    let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    let text: String = lines.map(|l| l + "\n").collect();
    let workers: Vec<_> = (0..THREADS)
    library: (usize, usize, usize),
    match cache {
    match edit {
    modules: BTreeMap<String, (usize, usize, usize)>,
    out
    out.sort();
    Removed(String),
    RemovedAlone(String),
    Renamed(String),
    RenamedAlone(String),
    std::fs::create_dir_all(to).expect("a directory");
    std::fs::write(parent, text).expect("the parent's header");
    walk(src, src, &mut out);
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
#[derive(Clone, Debug)]
#[derive(Debug, PartialEq, Eq)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt check --no-cache DIR` says. `incremental_oracle.rs` edits inside one file and never adds or removes one.
//! Edits of whole FILES of a library: a module's file removed or renamed, with its parent's `mod` line or without, a
//! module `M.S` added where `M` declares a type `S`, two files' texts exchanged. After each, `antt check DIR` over the cache as it stood before the edit must say what
/// mark (`""` or `"pub "`) and name, or none. The root has no such line.
/// Rewrites the `mod` line for the module file `f` in its parent's header: `to` gives the new line from the old one's
/// The cache is keyed by file path, so each thread keeps one directory of its own and fills a cache there once.
/// The module files under `src`, relative to it, sorted.
/// The output that must match with and without the cache.
/// What `antt check` says of the library in `dir`, and how many modules it loaded from the cache.
enum Edit {
fn a_check_over_the_cache_says_what_a_fresh_one_says_after_a_whole_file_edit() {
fn apply(edit: &Edit, src: &Path) {
fn check(dir: &Path, cache: Option<&Path>) -> (Said, usize) {
fn copy_dir(from: &Path, to: &Path) {
fn edits_of(src: &Path) -> Vec<Edit> {
fn mod_line(src: &Path, f: &str, to: impl Fn(&str, &str) -> Option<String>) {
fn modules_of(src: &Path) -> Vec<String> {
mod common;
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
}
}
