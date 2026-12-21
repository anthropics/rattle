// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE EXCEPTIONS to "what antt says of a library does not depend on `-j`" (docs/parallelism.md, "The
//! exceptions"), pinned AS THEY ARE: what `-j 1` says and what `-j 4` says. A change that cures one fails
//! its test here, and takes the exception out of the docs with the test. An exception that nobody knows
//! of has no test here: tests/schedule_oracle.rs and tests/walks_oracle.rs are to catch it (neither
//! sets `--arena-nodes`: whatever a term arena that fills does is under the first exception).
//!
//! One more case of the first, a run that a full arena ends at every `-j`, is pinned in
//! tests/cli_dir_cache.rs, `an_arena_that_fills_while_a_cached_module_loads_retires_no_artifact`.

mod common;

use std::path::{Path, PathBuf};

/// A project of one library `p` with these modules, written afresh under the temporary directory.
fn project(tag: &str, modules: &[(String, String)]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-exceptions-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let file = r#"{ "name": "p" }"#;
    common::write(root.join(antt_elab::project::PROJECT_FILE), file).expect("written");
    for (module, text) in modules {
        common::write(root.join(format!("src/{module}.antt")), text).expect("written");
    }
    root
}

/// `antt check -j threads flags… root`: the exit status, and both streams, standard output first, less
/// the seconds.
fn check(
    root: &Path,
    cache: Option<&Path>,
    threads: usize,
    flags: &[&str],
) -> (Option<i32>, String) {
    let mut c = std::process::Command::new(common::antt_program());
    c.args(["check", "-j", &threads.to_string()]).args(flags);
    match cache {
        Some(dir) => c.env("ANTT_CACHE_DIR", dir),
        None => c.arg("--no-cache"),
    };
    let out = (c.arg(root).env_remove("ANTT_CACHE_DEBUG").output()).expect("antt runs");
    let (said, err) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let lines: Vec<&str> = (said.lines().chain(err.lines()))
        .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
        .collect();
    (out.status.code(), lines.join("\n"))
}

/// The artifacts under `cache` go, the record packs stay.
fn leave_the_records_alone(cache: &Path) {
    let mut dirs = vec![cache.to_path_buf()];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).expect("a directory").flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if !p.to_string_lossy().ends_with(".decls.oantt") {
                common::remove_file(p).expect("removed");
            }
        }
    }
}

/// The names that items keep (here: what the clauses call the argument after the one that they match on) all stay in the one session.
/// So under an arena set small `-j 4` is refused as `-j 1` is.
#[test]
fn a_small_arena_serves_four_threads_no_better_than_one() {
    let mut modules = vec![(
        "Two".to_string(),
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
    )];
    for m in 0..18 {
        let mut text = "from p.Two use Two, ff, tt\n".to_string();
        for d in 0..60 {
            text += &format!(
                "\nabbrev g{d} : Two → Two → Two\ng{d} ff y{d}m{m} = y{d}m{m}\ng{d} tt z{d}m{m} = z{d}m{m}\n"
            );
        }
        modules.push((format!("M{m:02}"), text));
    }
    let root = project("arena", &modules);
    let small = ["--arena-nodes", "250000"];
    // (declarations are refused one by one, and the run goes to its end)
    let (alone, said) = check(&root, None, 1, &small);
    // (the arena is the run's room: `out-of-memory`, exit 3)
    assert_eq!(alone, Some(3), "{said}");
    assert!(
        said.contains(": ResourceLimit: ")
            && said.contains("term arena is full: its table of binder and field names has no room"),
        "{said}"
    );
    let (four, said) = check(&root, None, 4, &small);
    assert_eq!(four, Some(3), "{said}");
    let _ = std::fs::remove_dir_all(root);
}

/// Items' full names take no room in the arena, so a run that reads or writes the cache
/// needs no more of it for them than one that only elaborates. (It did, and that was
/// an exception, until the loader of an artifact's items stopped interning every string of the
/// file's table.)
#[test]
fn long_item_names_take_no_room_in_the_arena_however_a_module_comes_in() {
    let long = "ANameThatWouldTakeAGoodDealOfRoomInTheArenasTableOfNameBytes";
    let mut modules = vec![(
        "Two".to_string(),
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
    )];
    for m in 0..12 {
        let mut text = format!("from p.Two use Two, ff\n\n{long}0 : Two\n{long}0 = ff\n");
        for d in 1..=60 {
            text += &format!("\nabbrev {long}{d} : Two\n{long}{d} = {long}{}\n", d - 1);
        }
        modules.push((format!("{long}{m:02}"), text));
    }
    let root = project("names", &modules);
    // (all of these pass at 65536, the least the command takes; before, they needed 0.07 million
    // without a cache at `-j 1`, 2.8 at `-j 4` and warm, 5.6 over an empty cache at `-j 1`)
    let small = ["--arena-nodes", "400000"];
    let cache = root.join("cache");
    for threads in [1, 4] {
        let (cold, said) = check(&root, None, threads, &small);
        assert_eq!(cold, Some(0), "without a cache, -j {threads}: {said}");
        let _ = std::fs::remove_dir_all(&cache);
        for state in ["an empty cache", "a warm cache"] {
            let (ended, said) = check(&root, Some(&cache), threads, &small);
            assert_eq!(ended, Some(0), "over {state}, -j {threads}: {said}");
