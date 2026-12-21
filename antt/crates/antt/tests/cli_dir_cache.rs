// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check DIR` over a library twice against one artifact cache (docs/packaging.md §4.3a):
//! the first run elaborates every module and writes its artifact, the second LOADS every module
//! (nothing is elaborated, every kernel item is admitted on trust, and it says so) and reports the
//! same number of declarations admitted. Goes through the real binary and file system, which the in-process
//! test of the same property (`antt-elab`'s `tests/modules.rs`,
//! `a_library_check_loads_its_own_unchanged_modules_and_re_elaborates_above_an_edit`) does not.

mod common;

use common::{LibSummary, lib_summary, own, summary, summary_num};
use std::path::PathBuf;
use std::process::Command;

/// The standard library: a project every module of which is admitted (a library with a
/// rejected module would still load the others warm, but exits 1).
fn stdlib() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib")
}

/// An entry of a cache directory if it is a file (a checked file), what it holds if it is a folder
/// (`records`).
fn in_or_under(entry: std::fs::DirEntry) -> Vec<std::fs::DirEntry> {
    match std::fs::read_dir(entry.path()) {
        Ok(held) => held.flatten().collect(),
        Err(_) => vec![entry],
    }
}

/// `--step-limit` leaves the cache on: a run under a raised limit fills it, the next loads every
/// module; the default, which is below the limit the files state,
/// elaborates them again and leaves files that serve both.
#[test]
fn a_step_limit_leaves_the_cache_on() {
    let cache = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-step-limit-cache-{}", common::unique()));
    let check = |flags: &[&str]| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .arg("check")
            .args(flags)
            .arg(stdlib())
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        summary(&err)
    };
    let raised = ["--step-limit", "100000000"];
    let (modules, loaded, admitted) = check(&raised);
    assert!(modules > 1 && loaded == 0 && admitted > 0);
    assert_eq!(check(&raised), (modules, modules, admitted));
    assert_eq!(check(&[]), (modules, 0, admitted));
    assert_eq!(check(&[]), (modules, modules, admitted));
    assert_eq!(check(&raised), (modules, modules, admitted));
    let _ = std::fs::remove_dir_all(&cache);
}

/// A native extension leaves the cache on. The bridge library, which needs `nat` and names it in its project file, and the
/// standard library under it: one run fills the cache, the next takes every module from it. A run with NO extension on is
/// refused as it is with no cache, and leaves the files it could not use for the runs that can. The standard library's
/// files, which need no extension, serve runs under `--allow-native-ext` and without it.
#[test]
fn a_native_extension_leaves_the_cache_on() {
    let cache = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-native-cache-{}", common::unique()));
    let run = |flags: &[&str], dir: PathBuf| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .arg("check")
            .args(flags)
            .arg(dir)
            .output()
            .expect("antt runs");
        let said = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        (out.status.code(), said(&out.stdout) + &said(&out.stderr))
    };
    let accepted = |flags: &[&str], dir: PathBuf| {
        let (code, said) = run(flags, dir);
        assert_eq!(code, Some(0), "{flags:?}: {said}");
        said
    };
    let bridge = || stdlib().join("native");
    let nat = ["--allow-native-ext", "nat"];
    // (of the project's three libraries two are looked at: the bridge, and the standard library under it)
    let both = |said: &str| (lib_summary(said, "native"), lib_summary(said, "std"));
    let (cold, cold_std) = both(&accepted(&nat, bridge()));
    assert!(cold.modules >= 1 && cold.loaded == 0 && cold.admitted > 0 && cold.rejected == 0);
    assert!(cold_std.modules > 1);
    let warm = |s: LibSummary| LibSummary {
        loaded: s.modules,
        deps_loaded: s.deps,
        ..s
    };
    let all_loaded = (warm(cold), warm(cold_std));
    let said = accepted(&nat, bridge());
    assert_eq!(both(&said), all_loaded);
    // (nothing was checked in that run, so native code answered in no check of it: that is said, and that modules which
    // import the extension's module were taken from the cache. They were left unopened)
    let line = (said.lines().find(|l| l.contains("library `native`"))).expect("its summary");
    let want = "it answered in none of the checks by which this session admitted an item of this \
                library or of what it reaches; ";
    let cached = " module(s) taken from the cache import an extension's module themselves: the runs that \
                  cached them, and those that cached what rests on them, checked with native code enabled";
    assert!(line.contains(want) && line.contains(cached), "{said}");
    assert!(
        line.contains("not opened: this run's kernel saw none of their"),
        "{said}"
    );
    // (the standard library imports no extension, and its line has no such clause)
    let line = (said.lines().find(|l| l.contains("library `std`"))).expect("its summary");
    assert!(!line.contains(cached), "{said}");
    // with no extension on: refused, naming the flag, whatever the cache holds. (The bridge's own project file names its
    // extension, and a key is not inherited. So this run goes by a project file
    // that mounts the bridge and names none. A cached file goes by its library's and module's name and its
    // source's hash, not by the project's path, so this run meets the files that the runs above left.)
    let bare = cache.with_extension("no-key");
    std::fs::create_dir_all(&bare).expect("a folder for the project file");
    let native = std::fs::canonicalize(stdlib().join("native")).expect("a folder");
    let libraries = serde_json::json!({"name": "bare", "src": ".", "mounts": {"native": native}});
    std::fs::write(bare.join("Lib.antt"), "").expect("an empty root");
    std::fs::write(bare.join("antt-project.json"), libraries.to_string())
        .expect("the project file");
    let (code, said) = run(&[], bare.clone());
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("pass `--allow-native-ext nat`"), "{said}");
    let _ = std::fs::remove_dir_all(&bare);
    // and that run took nothing from the runs that have the flag
    assert_eq!(both(&accepted(&nat, bridge())), all_loaded);
    // by its own project file the bridge needs no flag, and takes what the runs under the flag left
    assert_eq!(both(&accepted(&[], bridge())), all_loaded);
    // the standard library's files were written under the flag and need no extension: a plain
    // check of that library loads them all, and so does one under the flag
    for flags in [&[][..], &nat[..]] {
        let s = lib_summary(&accepted(flags, stdlib()), "std");
        assert_eq!(
            (s.loaded, s.modules),
            (cold_std.modules, cold_std.modules),
            "{flags:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&cache);
}

/// What the rule above rests on: under a higher step limit the same elaboration runs to the same
/// end. The standard library checked into two empty caches, at the default limit and at twice
/// it, leaves the same artifacts but for the line that states the limit and the digest line.
#[test]
fn a_higher_step_limit_leaves_the_same_artifacts() {
    let fresh = |tag: &str| {
        option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!(
                "antt-test-step-limit-same-{tag}-{}",
                common::unique()
            ))
    };
    fn artifacts(dir: &std::path::Path, root: &std::path::Path, out: &mut Vec<(PathBuf, Vec<u8>)>) {
        for e in std::fs::read_dir(dir).expect("a directory").flatten() {
            let p = e.path();
            if p.is_dir() {
                artifacts(&p, root, out);
            } else if p.to_string_lossy().ends_with(".oantt")
                && !p.to_string_lossy().ends_with(".decls.oantt")
            {
                let bytes = std::fs::read(&p).expect("a file");
                // the header's lines, the two kinds above left out; then the body
                let mut kept = Vec::new();
                let mut pos = 0;
                while bytes[pos..].starts_with(b"--@ ") {
                    let end = pos
                        + bytes[pos..]
                            .iter()
                            .position(|&b| b == b'\n')
                            .expect("a line")
                        + 1;
                    let line = String::from_utf8_lossy(&bytes[pos..end]).into_owned();
                    pos = end;
                    if ["--@ seal ", "--@ limits ", "--@ head ", "--@ digest "]
                        .iter()
                        .any(|k| line.starts_with(k))
                    {
                        continue;
                    }
                    kept.extend(line.as_bytes());
                    if line.starts_with("--@ body ") {
                        break;
                    }
                }
                kept.extend(&bytes[pos..]);
                out.push((p.strip_prefix(root).expect("under it").to_path_buf(), kept));
            }
        }
    }
    let filled = |flags: &[&str], tag: &str| {
        let cache = fresh(tag);
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .arg("check")
            .args(flags)
            .arg(stdlib())
            .output()
            .expect("antt runs");
        assert_eq!(out.status.code(), Some(0), "{flags:?}");
        let mut files = Vec::new();
        artifacts(&cache, &cache, &mut files);
        files.sort();
        let _ = std::fs::remove_dir_all(&cache);
        files
    };
    let (at_default, raised) = (
        filled(&[], "default"),
        filled(&["--step-limit", "100000000"], "raised"),
    );
    assert!(at_default.len() > 1);
    assert_eq!(
        at_default.iter().map(|f| &f.0).collect::<Vec<_>>(),
        raised.iter().map(|f| &f.0).collect::<Vec<_>>()
    );
    for (a, b) in at_default.iter().zip(&raised) {
        assert!(a.1 == b.1, "{}", a.0.display());
    }
}

/// Several antt PROCESSES may use one cache directory at the same time: six start together on the
/// standard library over one EMPTY directory, racing to write every module's artifact and record
/// pack. Each reports the counts a check alone reports, and what they leave behind is whole: every
/// file prints (which checks its digest), no temporary is left, a later check loads every module.
#[test]
fn several_processes_share_one_cache_directory_at_once() {
    let fresh = |tag: &str| {
        option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-test-shared-{tag}-{}", common::unique()))
    };
    let check = |cache: &PathBuf| {
        Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", cache)
            // (its lines would read as complaints below)
            .env_remove("ANTT_CACHE_DEBUG")
            .arg("check")
            .arg(stdlib())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("antt starts")
    };
    let said = |p: std::process::Child| {
        let out = p.wait_with_output().expect("antt ends");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{err}");
        err
    };
    // what one check alone says, over a directory of its own
    let alone = fresh("alone");
    let lone = said(check(&alone));
    let (modules, loaded, admitted) = summary(&lone);
    assert!(modules > 1 && loaded == 0 && admitted > 0, "{lone}");
    // six at once over one empty directory
    let shared = fresh("six");
    let six: Vec<_> = (0..6).map(|_| check(&shared)).collect();
    for p in six {
        let err = said(p);
        // (how many modules it LOADED depends on who wrote what first: anything from none to all)
        let (m, _, a) = summary(&err);
        assert_eq!((m, a), (modules, admitted), "{err}");
        assert!(
            !err.contains("antt: cache:"),
            "a complaint about the cache:\n{err}"
        );
    }
    // what is left: the files that the check alone left (an artifact for each module, and a record pack for each that
    // declares something), each whole, and no temporary
    // (and the record of what was judged and the built-in modules' file: `antt print` below is not for them)
    let files_in = |cache: &PathBuf| -> Vec<PathBuf> {
        let mut files: Vec<PathBuf> = std::fs::read_dir(cache)
            .expect("cache dir")
            .flatten()
            .flat_map(in_or_under)
            .map(|e| e.path())
            .filter(|p| *p != cache.join("judged") && !p.ends_with("built-in"))
            .collect();
        files.sort();
        files
    };
    let left = files_in(&shared);
    assert!(
        shared.join("judged").is_file(),
        "no record of what was judged"
    );
    let as_alone = |f: &PathBuf| alone.join(f.strip_prefix(&shared).expect("below it"));
    assert_eq!(
        left.iter().map(as_alone).collect::<Vec<_>>(),
        files_in(&alone)
    );
    assert!(left.len() > modules, "{left:#?}");
    for f in &left {
        assert!(
            f.extension().is_some_and(|x| x == "oantt"),
            "a temporary left behind: {}",
            f.display()
        );
        let out = Command::new(common::antt_program())
            .arg("print")
            .arg(f)
            .output()
            .expect("antt runs");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{} does not print whole: {}",
            f.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // and a later check loads every module from it
    let warm = said(check(&shared));
    assert_eq!(summary(&warm), (modules, modules, admitted), "{warm}");
    let _ = std::fs::remove_dir_all(&alone);
    let _ = std::fs::remove_dir_all(&shared);
}

/// What antt writes into its cache does not depend on the process that wrote it or on `-j`: two
/// separate processes of one executable check the standard library where it stands into two
/// empty cache directories, one at `-j 1` and one at `-j 2` (what `-j` changes on an empty cache is
/// whether a module's record pack is saved on a thread of its own), and leave the same files with
/// the same bytes, artifacts and record packs alike. (One executable on one machine: another
/// build's files name that build in their `--@ kernel` header line, by design.)
#[test]
fn two_processes_write_the_same_bytes() {
    let fresh = |tag: &str| {
        option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-test-bytes-{tag}-{}", common::unique()))
    };
    // every file of a cache directory, by its path below it
    let files = |cache: &PathBuf| -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
        std::fs::read_dir(cache)
            .expect("the cache directory")
            .flatten()
            .flat_map(in_or_under)
            .map(|e| {
                let p = e.path();
                let rel = p
                    .strip_prefix(cache)
                    .expect("under the cache")
                    .to_path_buf();
                (rel, std::fs::read(&p).expect("a cache file"))
            })
            .collect()
    };
    // one cold check at `-j jobs`: what it reported, after requiring that it loaded nothing and
    // did write a cache directory (what it printed is in every message)
    let check = |cache: &PathBuf, jobs: &str| -> usize {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", cache)
            .args(["check", "-j", jobs])
            .arg(stdlib())
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "antt check -j {jobs}:\n{err}");
        let (modules, loaded, _) = summary(&err);
        assert!(
            modules > 1 && loaded == 0,
            "antt check -j {jobs} into an empty directory:\n{err}"
        );
        assert!(
            cache.is_dir(),
            "antt check -j {jobs} wrote no cache directory at {}:\n{err}",
            cache.display()
        );
        modules
    };
    let (one, two) = (fresh("j1"), fresh("j2"));
    let modules = check(&one, "1");
    assert_eq!(
        check(&two, "2"),
        modules,
        "the two runs saw different modules"
    );
    let (a, b) = (files(&one), files(&two));
    let places = format!(
        "the -j 1 run's files are under {}, the -j 2 run's under {} (both left in place)",
        one.display(),
        two.display()
    );
    // one artifact a module, and record packs among the files (the test beside this one pins
    // "two files a module" and says why)
    let pack = |p: &PathBuf| p.to_string_lossy().ends_with(".decls.oantt");
    // (beside them the record of what was judged and the built-in modules' file, whose bytes are held below like every file's)
    let record = |p: &PathBuf| p.ends_with("judged") || p.ends_with("built-in");
    assert_eq!(a.keys().filter(|p| record(p)).count(), 2, "{places}");
    assert_eq!(
        a.keys().filter(|p| !pack(p) && !record(p)).count(),
        modules,
        "not one artifact for each of the {modules} modules; {places}"
    );
    assert!(a.keys().any(pack), "no record pack was written; {places}");
    assert_eq!(
        a.keys().collect::<Vec<_>>(),
        b.keys().collect::<Vec<_>>(),
        "the two runs left different files (left: -j 1, right: -j 2); {places}"
    );
    for (rel, bytes) in &a {
        let other = &b[rel];
        let first = bytes.iter().zip(other).position(|(x, y)| x != y);
        assert!(
            bytes == other,
            "{} differs between the two runs: {} against {} bytes, first different byte at offset {:?}; {places}; compare `antt print` of the two files",
            rel.display(),
            bytes.len(),
            other.len(),
            first.unwrap_or(bytes.len().min(other.len()))
        );
    }
    let _ = std::fs::remove_dir_all(&one);
    let _ = std::fs::remove_dir_all(&two);
}

#[test]
fn a_second_directory_check_takes_every_module_from_the_cache_and_admits_the_same() {
    let cache = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-dircache-{}", common::unique()));
    let run = || {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .arg("check")
            .arg(stdlib())
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{err}");
        err
    };
    let cold = run();
    let (modules, loaded, admitted) = summary(&cold);
    assert!(modules > 1 && admitted > 0, "{cold}");
    assert_eq!(loaded, 0, "a cold cache loads nothing:\n{cold}");
    let warm = run();
    assert_eq!(
        summary(&warm),
        (modules, modules, admitted),
        "warm: every module loaded, the same declarations admitted\ncold:\n{cold}\nwarm:\n{warm}"
    );
    // `antt print` of one of the artifacts just written: header lines (the reads line among
    // them), the items, then the module's recorded reads of other modules in words (format 12)
    let artifact = std::fs::read_dir(&cache)
        .expect("cache dir")
        .flatten()
        .flat_map(in_or_under)
        .map(|e| e.path())
        .find(|p| {
            let n = p.file_name().unwrap().to_string_lossy().into_owned();
            n.ends_with("Int.oantt") && !n.ends_with(".decls.oantt")
        })
        .expect("Int's artifact in the cache");
    let out = Command::new(common::antt_program())
        .arg("print")
        .arg(&artifact)
        .output()
        .expect("antt runs");
    let printed = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(printed.contains("--@ reads complete "), "{printed}");
    assert!(
        printed.contains("-- reads of other modules' items ("),
        "the reads listing closes the print-out:\n{printed}"
    );
    assert!(
        printed
            .lines()
            .any(|l| l.starts_with("--   interface ") || l.starts_with("--   scope ")),
        "at least one read of another module (Nat's) in words:\n{printed}"
    );
    assert!(
        !warm.contains(" rejected,"),
        "no module was elaborated on the warm run:\n{warm}"
    );
    // with `-j 1` each artifact is read when the import graph reaches its module; with more threads
    // all are read before that: the same modules load and the same lines are said, timing aside
    let with_jobs = |n: &str| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .args(["check", "-j", n])
            .arg(stdlib())
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "antt check -j {n}:\n{err}");
        err.lines()
            .map(|l| l.split(", in ").next().unwrap_or(l).to_string())
            .collect::<Vec<_>>()
    };
    let (one, four) = (with_jobs("1"), with_jobs("4"));
    assert_eq!(
        one, four,
        "a warm check says different lines on one thread (left) and on four (right), timings aside"
    );
    assert!(
        four.iter().any(|l| l.contains("loaded from the cache")),
        "no line of the warm `-j 4` check says \"loaded from the cache\":\n{four:#?}"
    );
    // with nothing to elaborate no module is opened: each line says so, with the number of the kernel items in the
    // file, and the summary says how many that this run's kernel did not see
    let per_module = warm
        .lines()
        .filter(|l| l.contains(" kernel item(s) were not checked again)"))
        .count();
    assert_eq!(
        per_module, modules,
        "one line per unopened module:
{warm}"
    );
    assert!(
        warm.contains(&format!(
            "; {modules} of the unchanged module(s) not opened: "
        )),
        "{warm}"
    );
    let items = summary_num(&warm, " item(s) (--no-cache checks everything)");
    assert!(
        items >= admitted,
        "at least one kernel item per declaration: {items} for {admitted}
{warm}"
    );
    // `antt report` says per imported module whether THIS run's kernel checked it: false for
    // every import (all loaded: the directory checks above cached them), true
    // with no cache
    let kernel_checked = |flag: Option<&str>| -> Vec<bool> {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .arg("report")
            .args(flag)
            .arg(stdlib().join("src/HLevel.antt"))
            .output()
            .expect("antt runs");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let doc: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("the report is one JSON document");
        doc["modules"]
            .as_array()
            .expect("modules")
            .iter()
            .map(|m| m["kernel_checked"].as_bool().expect("kernel_checked"))
            .collect()
    };
    let trusted_imports = kernel_checked(None);
    assert!(
        !trusted_imports.is_empty() && trusted_imports.iter().all(|c| !c),
        "{trusted_imports:?}"
    );
    assert!(kernel_checked(Some("--no-cache")).iter().all(|c| *c));
    // ground truth is one flag away
    let out = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", &cache)
        .args(["check", "--no-cache"])
        .arg(stdlib())
        .output()
        .expect("antt runs");
    let nocache = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(summary(&nocache), (modules, 0, admitted), "{nocache}");
    assert!(!nocache.contains("trust"), "{nocache}");
    let _ = std::fs::remove_dir_all(&cache);
}

/// Two libraries in one project (`app` depends on `base`; the file lists app first): the check
/// takes `base` FIRST (dependencies before dependents) and, cold, `app`'s session already LOADS
/// the two modules of base that it imports from the artifacts base's own check just wrote — one artifact per module,
/// whichever session meets it (format 13) — instead of elaborating them again under their
/// `base.` names; warm, everything is loaded in both sessions; after a COMMENT is added to one of
/// `base`'s modules, base's session re-elaborates that module and LOADS the module above it
/// (nothing it read of it moved — format 12), and app's session loads both and holds its own
/// module by its reads; after the declaration moves universe, the modules above are re-elaborated
/// by their reads, each in its own library's session; the same is admitted throughout.
#[test]
fn a_dependency_library_s_modules_are_loaded_and_re_elaborated_only_when_what_they_read_moves() {
    let dir = std::env::temp_dir().join(format!("antt-dircache-deps-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("base/antt-project.json", r#"{"name":"base"}"#),
        (
            "base/src/Data/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "base/src/Data/Flip.antt",
            "from base.Data.Two use Two, ff, tt\n\nabbrev pub flip : Two → Two\nflip ff = tt\nflip tt = ff\n",
        ),
        (
            "app/antt-project.json",
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
        ),
        (
            "app/src/Main.antt",
            "from base.Data.Flip use flip\nfrom base.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = flip tt\n",
        ),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    let cache = dir.join("cache");
    let run = || {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .arg("check")
            .arg(dir.join("app"))
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{err}");
        err
    };
    let cold = run();
    // (app's root and its one module, with one declaration, over the two modules of base that it imports)
    let app = |loaded| LibSummary {
        deps: 2,
        deps_loaded: 2,
        ..own(2, loaded, 1)
    };
    let base = |stderr: &str| {
        let s = lib_summary(stderr, "base");
        (s.modules, s.loaded)
    };
    // (base's root, `Data`, and the two under it)
    assert_eq!(base(&cold), (4, 0), "{cold}");
    // (from nothing the run elaborates base's modules, once for both libraries)
    let from_nothing = LibSummary {
        deps_loaded: 0,
        ..app(0)
    };
    assert_eq!(lib_summary(&cold, "app"), from_nothing, "{cold}");
    // (dependencies first: base's summary line precedes app's though the file lists app first)
    assert!(
        cold.find("library `base`:") < cold.find("library `app`:"),
        "{cold}"
    );
    let warm = run();
    assert_eq!(lib_summary(&warm, "app"), app(2), "{warm}");
    assert_eq!(base(&warm), (4, 4), "{warm}");
    // a comment added to base's leaf: Two is elaborated (its source changed) and Flip, which imports
    // it, is LOADED — Two moved below it, but none of its recorded reads of it reads differently
    // (format 12); Main is held by its reads likewise; the verdict and count stand
    common::write(
        dir.join("base/src/Data/Two.antt"),
        "pub data Two : Type 0 where\n  ff tt : Two\n-- edited\n",
    )
    .unwrap();
    let edited = run();
    assert_eq!(base(&edited), (4, 3), "{edited}");
    // (of base's two modules that app reaches, how many the run took from the cache)
    let with = |deps_loaded, app: LibSummary| LibSummary { deps_loaded, ..app };
    assert_eq!(lib_summary(&edited, "app"), with(1, app(2)), "{edited}");
    // base's leaf moved to another UNIVERSE (its export set unchanged, its declaration's hash
    // not): Flip read Two's interface and Main read Flip's — both elaborated again BY THEIR READS,
    // their own sources untouched, and still admitted (a `mod` line loads nothing: the modules above them, which
    // only declare them, are loaded)
    common::write(
        dir.join("base/src/Data/Two.antt"),
        "pub data Two : Type 1 where\n  ff tt : Two\n",
    )
    .unwrap();
    let moved = run();
    assert_eq!(base(&moved), (4, 2), "{moved}");
    assert_eq!(lib_summary(&moved, "app"), with(0, app(1)), "{moved}");
    assert_eq!(lib_summary(&run(), "app"), app(2));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A checked file is found by its module's name, wherever the module's source lies.
/// So over one cache directory a second checkout of a project, and a project moved elsewhere, load
/// what the first place's check wrote. A checkout whose text differs elaborates what differs, and
/// the first place then does so again: the directory holds one file a module.
#[test]
fn a_second_checkout_and_a_moved_root_load_what_the_first_wrote() {
    let dir = std::env::temp_dir().join(format!("antt-dircache-places-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let files = [
        ("base/antt-project.json", r#"{"name":"base"}"#),
        (
            "base/src/Data/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "app/antt-project.json",
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
        ),
        (
            "app/src/Main.antt",
            "from base.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = tt\n",
        ),
    ];
    let place = |root: &str| {
        for (rel, text) in files {
            let p = dir.join(root).join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            common::write(p, text).unwrap();
        }
    };
    let cache = dir.join("cache");
    let run = |root: &str| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .arg("check")
            .arg(dir.join(root).join("app"))
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{root}: {err}");
        err
    };
    // (app's root and its one module over the one module of base that it imports; cold, when the run elaborates that
    // one too, then warm, then with `Main` alone elaborated)
    let check_app = |root: &str| lib_summary(&run(root), "app");
    let cold = LibSummary {
        deps: 1,
        deps_loaded: 0,
        ..own(2, 0, 1)
    };
    let warm = LibSummary {
        loaded: 2,
        deps_loaded: 1,
        ..cold
    };
    let main_again = LibSummary { loaded: 1, ..warm };
    place("one");
    assert_eq!(check_app("one"), cold);
    assert_eq!(check_app("one"), warm);
    // a second checkout of the same sources is warm at once
    place("two");
    let second = run("two");
    assert_eq!(lib_summary(&second, "base"), own(3, 3, 1), "{second}");
    assert_eq!(lib_summary(&second, "app"), warm, "{second}");
    assert_eq!(check_app("one"), warm);
    // and so is the first checkout, moved
    std::fs::rename(dir.join("one"), dir.join("moved")).unwrap();
    let moved = run("moved");
    assert_eq!(lib_summary(&moved, "base"), own(3, 3, 1), "{moved}");
    assert_eq!(lib_summary(&moved, "app"), warm, "{moved}");
    // another text in one place: that place elaborates it, and then the other place its own
    let main = "from base.Data.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n";
    common::write(dir.join("two/app/src/Main.antt"), main).unwrap();
    assert_eq!(check_app("two"), main_again);
    assert_eq!(check_app("two"), warm);
    assert_eq!(check_app("moved"), main_again);
    assert_eq!(check_app("moved"), warm);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A cache directory that cannot be written costs one line on stderr and nothing else: the same
/// verdicts, the same exit code, the imports counted as "could not be cached" (not as "not
/// cacheable", which is about a module's content), and every later run says it again. The
/// directory here can be created by nobody, root included: its parent is a regular file.
#[test]
fn an_unwritable_cache_directory_is_said_once_and_changes_nothing_else() {
    let dir = std::env::temp_dir().join(format!("antt-unwritable-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        (
            "src/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "src/Use.antt",
            "from p.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n",
        ),
        // (a rejected declaration in a module nothing imports: the directory check then has
        // something on stdout and exits 1, with or without a cache)
        (
            "src/Bad.antt",
            "from p.Two use Two\n\nabbrev pub y : Two\ny = nothing-of-that-name\n",
        ),
        ("blocker", "a regular file where a directory is wanted\n"),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    let run_on = |target: &str, cache: Option<&std::path::Path>, threads: Option<&str>| {
        let mut c = Command::new(common::antt_program());
        c.arg("check");
        if let Some(n) = threads {
            c.args(["-j", n]);
        }
        match cache {
            Some(d) => c.env("ANTT_CACHE_DIR", d),
            None => c.arg("--no-cache"),
        };
        let out = c.arg(dir.join(target)).output().expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let run = |target: &str, cache: Option<&std::path::Path>| run_on(target, cache, None);
    let said = |stderr: &str| {
        stderr
            .matches("could not write to the cache directory")
            .count()
    };
    let unwritable = dir.join("blocker/cache");
    for (target, exit) in [("src/Use.antt", 0), (".", 1)] {
        let (code0, out0, err0) = run(target, None);
        assert_eq!((code0, said(&err0)), (Some(exit), 0), "{err0}");
        assert_eq!(out0.is_empty(), exit == 0, "{out0}");
        for _ in 0..2 {
            let (code, out, err) = run(target, Some(&unwritable));
            assert_eq!((code, &out), (code0, &out0), "{err}");
            assert_eq!(said(&err), 1, "{err}");
            assert!(err.contains("verdicts are unaffected"), "{err}");
        }
        // the same whether a module's record pack is saved on the calling thread (`-j 1`) or on
        // one of its own (`-j 2`), whatever the machine's default
        for threads in ["1", "2"] {
            let (code, out, err) = run_on(target, Some(&unwritable), Some(threads));
            assert_eq!((code, &out), (code0, &out0), "-j {threads}: {err}");
            assert_eq!(said(&err), 1, "-j {threads}: {err}");
        }
    }
    // the file check's own line counts its import as the directory's failure, not the module's
    let (_, _, err) = run("src/Use.antt", Some(&unwritable));
    assert!(
        err.contains("; 1 imported module(s) elaborated but not written to the cache")
            && !err.contains("not cacheable"),
        "{err}"
    );
    assert!(!unwritable.exists());
    let _ = std::fs::remove_dir_all(&dir);
}

/// One module's place in the cache directory cannot take a file: a folder is in the way. A module that names it, by a `use` line or by a whole
/// path alone, is left neither a file nor a marker, on one thread or on several. A module beside
/// them is cached.
#[test]
fn nothing_is_left_above_a_module_whose_file_cannot_be_written_on_any_number_of_jobs() {
    let dir = std::env::temp_dir().join(format!("antt-blocked-place-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        (
            "src/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "src/Use.antt",
            "from p.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n",
        ),
        (
            "src/ByAPath.antt",
            "abbrev pub y : p.Two.Two\ny = p.Two.ff\n",
        ),
        (
            "src/Other.antt",
            "pub data One : Type 0 where\n  one : One\n",
        ),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    for jobs in ["1", "2", "4"] {
        let cache = dir.join(format!("cache-{jobs}"));
        std::fs::create_dir_all(cache.join("p.Two.oantt")).unwrap();
        for run in ["first", "second"] {
            let out = Command::new(common::antt_program())
                .env("ANTT_CACHE_DIR", &cache)
                .env_remove("ANTT_CACHE_DEBUG")
                .args(["check", "-j", jobs])
                .arg(&dir)
                .output()
                .expect("antt runs");
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(0), "-j {jobs}, {run} run: {err}");
            for (module, left) in [("Use", false), ("ByAPath", false), ("Other", true)] {
                assert_eq!(
                    cache.join(format!("p.{module}.oantt")).exists(),
                    left,
                    "-j {jobs}, {run} run: {module}: {err}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module with a rejected declaration gets a checked file in part from whichever library's session
/// meets it first. The file states the refusal, so the other library's session, meeting it, elaborates the module from
/// source as well and says it is not admitted in full. Both say the same on every run, the file
/// reads the same throughout, and the sound module beside it is cached and loaded as usual.
#[test]
fn a_file_in_part_that_one_root_wrote_is_met_by_the_other() {
    let dir = std::env::temp_dir().join(format!("antt-dircache-marker-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("base/antt-project.json", r#"{"name":"base"}"#),
        (
            "base/src/Data/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "base/src/Data/Bad.antt",
            "from base.Data.Two use Two, tt\n\nabbrev pub ok : Two\nok = tt\n\nabbrev pub bad : Two\nbad = Two\n",
        ),
        (
            "app/antt-project.json",
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
        ),
        (
            "app/src/Main.antt",
            "from base.Data.Bad use ok\nfrom base.Data.Two use Two\n\nabbrev pub x : Two\nx = ok\n",
        ),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    let cache = dir.join("cache");
    let run = |root: &str| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .arg("check")
            .arg(dir.join(root))
            .output()
            .expect("antt runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(1), "{root}: {err}");
        let errors = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(errors.matches("(in `bad`)").count(), 1, "{root}: {errors}");
        // (what is said of Bad, but for how much of it came from the cache this time)
        let of_bad: Vec<String> = err
            .lines()
            .filter(|l| l.contains("Bad.antt"))
            .map(|l| l.split(" (unchanged since").next().unwrap_or(l))
            .map(|l| {
                (l.replace(", 0 with holes", "").split("; "))
                    .filter(|part| !part.contains("from the cache"))
                    .collect::<Vec<_>>()
                    .join("; ")
            })
            .collect();
        assert!(
            of_bad.iter().any(|l| l.contains("1 rejected")),
            "{root}: {err}"
        );
        (of_bad, err)
    };
    let left = || {
        let found = std::fs::read(cache.join("base.Data.Bad.oantt")).expect("a file");
        let head = antt_elab::artifact::Header::parse(&found).expect("a head");
        assert!(!head.source_only && head.skipped.is_none());
        assert_eq!(head.refused, ["bad"]);
        found
    };
    // base's own session writes it; app's session then meets the file
    let (from_base, _) = run("base");
    let written = left();
    let (from_app, _) = run("app");
    assert!(
        from_app
            .iter()
            .any(|l| l.contains("reached through `app`'s dependencies) not admitted in full")),
        "{from_app:?}"
    );
    assert!(
        left() == written,
        "the file reads otherwise after the other root"
    );
    assert_eq!(run("app").0, from_app);
    let (again, second) = run("base");
    assert_eq!(again, from_base);
    assert!(
        second.contains("Two.antt: 1 declaration(s) admitted (unchanged since it was last checked: loaded from the cache"),
        "{second}"
    );
    assert!(left() == written);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `antt nf` and `antt type` check the file over the same cache as `antt check`: asked on an empty
/// cache they fill it, so the check that follows loads every import; asked on a full one they load
/// every import themselves (the cache's debug lines show it) and answer as they do with it off.
/// `antt info` loads them too.
#[test]
fn nf_type_and_info_use_the_checked_module_cache() {
    let dir = std::env::temp_dir().join(format!("antt-dircache-queries-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("antt-project.json", r#"{"name":"lib"}"#),
        (
            "src/Data/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "src/Data/Flip.antt",
            "from lib.Data.Two use Two, ff, tt\n\nabbrev pub flip : Two → Two\nflip ff = tt\nflip tt = ff\n",
