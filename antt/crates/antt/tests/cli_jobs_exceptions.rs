










                    "{native}\nabbrev sum : Id ℕ (2 + 3) 5\nsum = refl\n\nabbrev pub five : ℕ\nfive = 2 + 3\n"
                    "{native}from p.N1 use five\n\nabbrev pub ten : Id ℕ (five + five) 10\nten = refl\n"
                    .to_string(),
                "\nabbrev g{d} : Two → Two → Two\ng{d} ff y{d}m{m} = y{d}m{m}\ng{d} tt z{d}m{m} = z{d}m{m}\n"
                "A".to_string(),
                "B".to_string(),
                "data One : Type 0 where\n  one : One\n".to_string(),
                "data One : Type 0 where\n  one : One\n".to_string(),
                "from p.A use Two, a\nuse p.Z\n\nabbrev pub b : Two\nb = a\n".to_string(),
                "N1".to_string(),
                "N2".to_string(),
                "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub a : Two\na = ff\n"
                "use p.N1\n\npub data One : Type 0 where\n  one : One\n".to_string(),
                "Z".to_string(),
                "Z0".to_string(),
                "Z1".to_string(),
                ),
                ),
                common::remove_file(p).expect("removed");
                dirs.push(p);
                format!(
                format!(
            "data One : Type 0 where\n  one : One\n".to_string(),
            "{:?}\n{}\n{}",
            && said.contains("term arena is full: its table of binder and field names has no room"),
            (
            (
            (
            (
            (
            (
            (
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            .count()
            .env_remove("ANTT_CACHE_DEBUG");
            .expect(&all);
            .filter(|l| l.contains("the time of the thread that chooses"))
            .lines()
            .split_once(" kernel item(s) admitted on trust")
            // (`Z0` is ready when `N1` is, and `Z1` when `N2` is, so there is work side by side. Nothing uses `Z1`'s line, and no checked file says so.)
            // (so that `A` gets a copy: it would get none with nothing else ready beside it)
            assert_eq!(ended, Some(0), "over {state}, -j {threads}: {said}");
            format!("M{n}"),
            if p.is_dir() {
            let (ended, said) = check(&root, Some(&cache), threads, &small);
            let p = e.path();
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stdout),
            text += &format!(
            text += &format!("\nabbrev {long}{d} : Two\n{long}{d} = {long}{}\n", d - 1);
            }
            } else if !p.to_string_lossy().ends_with(".decls.oantt") {
        "it answered in the checks of 3 kernel item(s) of this library or of what it reaches";
        "ledger",
        "note",
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
        "Two".to_string(),
        "Two".to_string(),
        "{said}"
        &[
        &[
        (
        (number.parse().expect(&all), format!("{before}{after}"))
        )
        );
        .collect();
        .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
        ],
        ],
        assert_eq!(check(&root, Some(&cache), 1, &[]).0, Some(0));
        assert_eq!(check(&root, Some(&cache), 1, &flags).0, Some(0));
        assert_eq!(cold, Some(0), "without a cache, -j {threads}: {said}");
        assert_eq!(status, Some(0), "{said}");
        c.arg(root.join("src/B.antt")).arg("b");
        c.args(["check", "-j", &threads.to_string()]).arg(&root);
        c.args(["nf", "--shared", "-j", &threads.to_string()]);
        c.env("ANTT_CACHE_DIR", &cache)
        c.env("ANTT_CACHE_DIR", root.join(format!("cache-{threads}")));
        common::write(root.join(format!("src/{module}.antt")), text).expect("written");
        for d in 0..60 {
        for d in 1..=60 {
        for e in std::fs::read_dir(&d).expect("a directory").flatten() {
        for state in ["an empty cache", "a warm cache"] {
        leave_the_records_alone(&cache);
        leave_the_records_alone(&cache);
        let (before, rest) = all.split_once("this answer rests on ").expect(&all);
        let (cold, said) = check(&root, None, threads, &small);
        let (number, after) = rest
        let (status, said) = check(&root, Some(&cache), threads, &flags);
        let _ = std::fs::remove_dir_all(&cache);
        let all = format!(
        let cache = root.join(format!("cache-{threads}"));
        let cache = root.join(format!("cache-{threads}"));
        let mut c = std::process::Command::new(common::antt_program());
        let mut c = std::process::Command::new(common::antt_program());
        let mut text = "from p.Two use Two, ff, tt\n".to_string();
        let mut text = format!("from p.Two use Two, ff\n\n{long}0 : Two\n{long}0 = ff\n");
        let out = c.env("ANTT_CACHE_DEBUG", "1").output().expect("antt runs");
        let out = c.output().expect("antt runs");
        modules.push((format!("M{m:02}"), text));
        modules.push((format!("{long}{m:02}"), text));
        None => c.arg("--no-cache"),
        said
        said.contains(": ResourceLimit: ")
        Some(dir) => c.env("ANTT_CACHE_DIR", dir),
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout),
        }
        }
        }
        }
    (out.status.code(), lines.join("\n"))
    );
    );
    );
    );
    )];
    )];
    // (all of these pass at 65536, the least the command takes; before, they needed 0.07 million
    // (declarations are refused one by one, and the run goes to its end)
    // (the arena is the run's room: `out-of-memory`, exit 3)
    // the note's number, and everything printed with the number cut out
    // without a cache at `-j 1`, 2.8 at `-j 4` and warm, 5.6 over an empty cache at `-j 1`)
    assert!(
    assert!(alone == on_threads && alone > 0, "{on_threads}\n{said}");
    assert!(alone.contains(none), "{alone}");
    assert!(alone.contains(some), "{alone}");
    assert_eq!((told(1), told(4)), (0, 1), "[needs a calm machine]");
    assert_eq!(alone, on_threads);
    assert_eq!(alone, on_threads);
    assert_eq!(alone, Some(3), "{said}");
    assert_eq!(four, Some(3), "{said}");
    assert_eq!(said, theirs);
    c.args(["check", "-j", &threads.to_string()]).args(flags);
    cache: Option<&Path>,
    common::write(root.join(antt_elab::project::PROJECT_FILE), file).expect("written");
    flags: &[&str],
    for (module, text) in modules {
    for m in 0..12 {
    for m in 0..18 {
    for threads in [1, 4] {
    let ((alone, said), (on_threads, theirs)) = (said_at(1), said_at(4));
    let (alone, on_threads) = (said_at(1), said_at(4));
    let (alone, said) = check(&root, None, 1, &small);
    let (four, said) = check(&root, None, 4, &small);
    let (said, err) = (
    let [alone, on_threads] = [1, 4].map(|threads| check(&root, None, threads, &flags).1);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(root);
    let _ = std::fs::remove_dir_all(root);
    let _ = std::fs::remove_dir_all(root);
    let _ = std::fs::remove_dir_all(root);
    let _ = std::fs::remove_dir_all(root);
    let beside = |n: usize| {
    let cache = root.join("cache");
    let file = r#"{ "name": "p" }"#;
    let flags = ["--allow-native-ext", "nat"];
    let lines: Vec<&str> = (said.lines().chain(err.lines()))
    let long = "ANameThatWouldTakeAGoodDealOfRoomInTheArenasTableOfNameBytes";
    let mut c = std::process::Command::new(common::antt_program());
    let mut dirs = vec![cache.to_path_buf()];
    let mut modules = vec![(
    let mut modules = vec![(
    let native = "from Prim.Native.Nat use ℕ, ◌+◌\n";
    let none = "it answered in none of the checks by which this session admitted an item of this library or of what it reaches, and the items admitted on trust had no check in it";
    let out = (c.arg(root).env_remove("ANTT_CACHE_DEBUG").output()).expect("antt runs");
    let root = project(
    let root = project(
    let root = project("arena", &modules);
    let root = project("names", &modules);
    let root = project("witness", &[beside(0), beside(1), beside(2), beside(3)]);
    let root = std::env::temp_dir().join(format!("antt-exceptions-{tag}-{}", std::process::id()));
    let said_at = |threads: usize| -> (usize, String) {
    let said_at = |threads: usize| -> String {
    let small = ["--arena-nodes", "250000"];
    let small = ["--arena-nodes", "400000"];
    let some =
    let told = |threads: usize| -> usize {
    match cache {
    root
    root: &Path,
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    threads: usize,
    while let Some(d) = dirs.pop() {
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
) -> (Option<i32>, String) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! exceptions"), pinned AS THEY ARE: what `-j 1` says and what `-j 4` says. A change that cures one fails
//! its test here, and takes the exception out of the docs with the test. An exception that nobody knows
//! of has no test here: tests/schedule_oracle.rs and tests/walks_oracle.rs are to catch it (neither
//! One more case of the first, a run that a full arena ends at every `-j`, is pinned in
//! sets `--arena-nodes`: whatever a term arena that fills does is under the first exception).
//! tests/cli_dir_cache.rs, `an_arena_that_fills_while_a_cached_module_loads_retires_no_artifact`.
//! THE EXCEPTIONS to "what antt says of a library does not depend on `-j`" (docs/parallelism.md, "The
/// `antt check -j threads flags… root`: the exit status, and both streams, standard output first, less
/// `the_command_says_the_same` in tests/schedule_oracle.rs would pass if the command walked no module on another thread. The witness: the cache's debug line on the time of the
/// A project of one library `p` with these modules, written afresh under the temporary directory.
/// an exception, until the loader of an artifact's items stopped interning every string of the
/// code says the same, there and without a cache.
/// file's table.)
/// Items' full names take no room in the arena, so a run that reads or writes the cache
/// needs no more of it for them than one that only elaborates. (It did, and that was
/// No exception: over a cache that has a module's records and not its artifact, the unchanged groups are installed on trust, on whichever thread. The clause on native
/// Nor for a file that is loaded whole: the note of `nf --shared` says on how many items taken on trust the answer rests.
/// So under an arena set small `-j 4` is refused as `-j 1` is.
/// The artifacts under `cache` go, the record packs stay.
/// The names that items keep (here: what the clauses call the argument after the one that they match on) all stay in the one session.
/// the seconds.
/// thread that chooses, printed only where it has.
fn a_small_arena_serves_four_threads_no_better_than_one() {
fn at_j4_four_modules_are_walked_side_by_side() {
fn check(
fn leave_the_records_alone(cache: &Path) {
fn long_item_names_take_no_room_in_the_arena_however_a_module_comes_in() {
fn nfs_note_counts_the_same_items_on_threads() {
fn project(tag: &str, modules: &[(String, String)]) -> PathBuf {
fn the_clause_on_native_code_is_the_same_on_threads() {
mod common;
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
