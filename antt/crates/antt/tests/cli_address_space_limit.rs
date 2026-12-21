// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt` under an address-space limit (`ulimit -v`): when it cannot get the address space it
//! needs (the working thread's stack, a session's term arena) it says so and exits 3 (it could not tell), and the
//! language server answers with one diagnostic and serves on; it never panics. Linux only: the
//! limit is set through the shell's `ulimit -v`, which macOS does not honor.
#![cfg(target_os = "linux")]

mod common;

use std::process::Command;

fn root() -> String {
    concat!(env!("CARGO_MANIFEST_DIR"), "/../..").to_string()
}

/// `antt <args>` under `ulimit -v <kib>`: its exit code and what it wrote to stderr.
fn under_limit(kib: u64, args: &[&str]) -> (Option<i32>, String) {
    let unused = std::env::temp_dir().join("antt-cli-limit-no-cache");
    under_limit_in(kib, &unused, false, args)
}

/// [`under_limit`] with `cache` as the cache directory; `cache_debug` adds the cache's own
/// account of what it reused (`ANTT_CACHE_DEBUG`) to stderr.
fn under_limit_in(
    kib: u64,
    cache: &std::path::Path,
    cache_debug: bool,
    args: &[&str],
) -> (Option<i32>, String) {
    let quoted: Vec<String> = std::iter::once(common::antt_program())
        .chain(args.iter().copied())
        .map(|a| format!("'{}'", a.replace('\'', "'\\''")))
        .collect();
    let mut sh = Command::new("sh");
    sh.arg("-c")
        .arg(format!("ulimit -v {kib} && exec {}", quoted.join(" ")))
        // (printing a backtrace needs memory that the limit takes away)
        .env_remove("RUST_BACKTRACE")
        .env("ANTT_CACHE_DIR", cache);
    if cache_debug {
        sh.env("ANTT_CACHE_DEBUG", "1");
    }
    let out = sh.output().expect("sh runs");
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    // (a harness that itself runs under a hard limit below `kib` cannot raise it)
    assert!(
        !err.contains("ulimit:"),
        "the shell could not set ulimit -v {kib}: {err}"
    );
    (out.status.code(), err)
}

/// The checking pool is no larger than the limit has room for, whatever `-j` asks: each helper thread
/// reserves 1 GiB for its stack, and a pool that started helpers until the system refused one
/// left no address space for the heap (the process aborted, or a sound item was refused for want of
/// memory). `--timings` says how many helpers the pool may start.
#[test]
fn the_pool_is_no_larger_than_the_limit_has_room_for() {
    let file = format!("{}/fixtures/accept/core/Church.core.antt", root());
    for (gib, helpers) in [(4, 0), (8, 1), (16, 3)] {
        let (code, err) = under_limit(gib << 20, &["check", "--timings", "-j", "64", &file]);
        assert_eq!(code, Some(0), "{gib} GiB: {err}");
        assert!(
            err.contains(&format!(" of {helpers} helpers started)")),
            "{gib} GiB: {err}"
        );
    }
}

/// Stacks count whole against a limit on data too (`ulimit -d`): the pool goes by it, and so do the threads that walk modules, of which the system then refuses none.
#[test]
fn threads_go_by_a_limit_on_data_too() {
    let root = root();
    let check = |args: String| {
        let antt = common::antt_program();
        let line = format!("ulimit -d 10485760 && exec '{antt}' check --no-cache -j 64 {args}");
        let out = Command::new("sh").arg("-c").arg(line).output();
        let out = out.expect("sh runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{err}");
        err
    };
    let file = format!("--timings '{root}/fixtures/accept/core/Church.core.antt'");
    let err = check(file);
    assert!(err.contains(" of 2 helpers started)"), "{err}");
    let err = check(format!("'{root}/port/cubical'"));
    assert!(!err.contains("the system started only"), "{err}");
}

/// A limit smaller than the working thread's own 1 GiB stack: whatever else the process holds,
/// the thread cannot be started — said, with what to raise, and exit 3, on a surface file, a
/// core-format file and a project alike.
#[test]
fn no_room_for_the_working_thread_is_a_refusal_not_a_panic() {
    let root = root();
    for target in [
        format!("{root}/lib/src/Algebra.antt"),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
        format!("{root}/lib"),
    ] {
        let (code, err) = under_limit(1_000_000, &["check", "--no-cache", &target]);
        assert_eq!(code, Some(3), "{target}: {err}");
        assert!(
            err.contains("antt: cannot start antt's working thread, which reserves 1 GiB")
                && err.contains("ulimit -v")
                && !err.contains("panicked"),
            "{target}: {err}"
        );
    }
}

/// The limit the working thread's refusal gives is enough for `antt check` and `antt info`. Under
/// 3 GiB `antt check` passes a small surface file; `antt info` analyzes it and a core-format file.
/// (This limit is the message's own figure, so it is fixed here, not measured as below.)
#[test]
fn the_limit_the_working_thread_refusal_gives_is_enough() {
    let root = root();
    let file = format!("{root}/lib/src/Algebra.antt");
    let (_, said) = under_limit(1_000_000, &["check", "--no-cache", &file]);
    assert!(
        said.contains(
            "a session's term arena as well (at most a quarter of the limit, or the size"
        ),
        "{said}"
    );
    // (the total counts mimalloc's start-up reservation)
    assert!(
        said.ends_with(
            "In all, a small file is checked, or analyzed by `antt info` or `antt lsp`, from a \
             limit of about 3 GiB (`ulimit -v 3145728`)\n"
        ),
        "{said}"
    );
    const GIB_IN_KIB: u64 = 1 << 20;
    let (code, err) = under_limit(3 * GIB_IN_KIB, &["check", "--no-cache", &file]);
    assert_eq!(code, Some(0), "check under 3 GiB: {err}");
    for file in [
        file.clone(),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
    ] {
        let spec = format!("{file}:1:1");
        let (code, err) = under_limit(3 * GIB_IN_KIB, &["info", &spec, "--no-cache"]);
        assert_eq!(code, Some(0), "info of {file} under 3 GiB: {err}");
    }
}

/// A limit with room for the arena antt reserves and releases at start-up, but not for the
/// working thread's stack and the session's own arena together: the session's reservation is
/// refused with the same message as the first one's, and exit 3 — on a file, a core-format file
/// and a project.
/// The limit is found, not assumed (the process's own baseline differs by allocator and
/// machine): the smallest, in steps of 100 MB, at which the first reservation passes — a file
/// that does not exist is then the complaint — and 300 MB above it, well inside the 1 GiB the
/// thread's stack takes next.
#[test]
fn a_session_arena_refused_after_the_first_reservation_passed_is_a_refusal_not_a_panic() {
    const ARENA: &[&str] = &["--arena-nodes", "100000000"];
    let first_passes = |kib: u64| {
        let (code, err) = under_limit(kib, &[&["check"], ARENA, &["/nonexistent.antt"]].concat());
        // (a reservation refused: antt could not tell, 3; a file that is not there: called incorrectly, 2)
        let passed = err.contains("cannot read /nonexistent.antt");
        assert_eq!(code, Some(if passed { 2 } else { 3 }), "{err}");
        passed
    };
    let smallest = (24..=80)
        .map(|k| k * 100_000)
        .find(|&kib| first_passes(kib))
        .expect("a 3.6 GiB arena is reserved somewhere under an 8 GB limit");
    let root = root();
    for target in [
        format!("{root}/lib/src/Algebra.antt"),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
        format!("{root}/lib"),
    ] {
        let (code, err) = under_limit(
            smallest + 300_000,
            &[&["check", "--no-cache"], ARENA, &[&target]].concat(),
        );
        assert_eq!(
            code,
            Some(3),
            "{target} under {}: {err}",
            smallest + 300_000
        );
        assert!(
            err.contains("cannot open a session's term arena (100000000 term nodes, ")
                && err.contains("--arena-nodes")
                && !err.contains("panicked"),
            "{target}: {err}"
        );
    }
}

/// A cache serves a run under a lower limit than its maker's, though that run's arena is smaller.
#[test]
fn a_cache_serves_a_run_under_a_lower_limit_than_its_makers() {
    let dir = std::env::temp_dir().join(format!("antt-limit-served-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let project = r#"{"name":"p"}"#;
    common::write(dir.join("antt-project.json"), project).unwrap();
    let two = "pub data Two : Type 0 where\n  ff tt : Two\n";
    common::write(dir.join("src/Two.antt"), two).unwrap();
    let check = |kib| {
        let args = ["check", "-j", "1", dir.to_str().unwrap()];
        under_limit_in(kib, &dir.join("cache"), true, &args)
    };
    assert_eq!(check(16_000_000).0, Some(0));
    std::fs::remove_file(dir.join("cache/judged")).expect("the run before has left it");
    let (code, err) = check(8_000_000);
    assert!(
        code == Some(0) && !err.contains("fit none of them"),
        "{err}"
    );
    assert!(err.contains("left unopened"), "{err}");
    // (a refusal that was worded under the lower limit is kept under it, and worded anew under the higher one, whose words serve both)
    common::write(dir.join("src/Bad.antt"), "abbrev y : Type 1\ny = nowhere\n").unwrap();
    let kept = [8, 8, 16, 8].map(|gb| !check(gb * 1_000_000).1.contains("Bad: elaborating"));
    assert_eq!(kept, [false, true, false, true]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A warm check fits in the address space the cold one did. `Bad` has a rejected declaration, so
/// it is never cached whole: a run without the record of what was judged elaborates it, and takes its admitted
/// declarations from the cache into the session's own table. The limit is measured: the smallest
/// the cold check finishes under, plus 100 MB.
#[test]
fn a_warm_check_that_installs_cache_records_fits_where_the_cold_check_did() {
    const ARENA: &[&str] = &["--arena-nodes", "1048576"];
    let dir = std::env::temp_dir().join(format!("antt-limit-warm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        (
            "src/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "src/Bad.antt",
            "from p.Two use Two, ff, tt\n\nabbrev pub a : Two\na = ff\n\nabbrev pub b : Two\nb = tt\n\nabbrev pub y : Two\ny = nothing-of-that-name\n",
        ),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    let cache = dir.join("cache");
    let target = dir.to_str().unwrap();
    let check = |kib: u64, jobs: &str| {
        under_limit_in(
            kib,
            &cache,
            true,
            &[&["check", "-j", jobs], ARENA, &[target]].concat(),
        )
    };
    let verdict = "3 declaration(s) admitted, 1 not";
    let smallest = (11..=60)
        .map(|k| k * 100_000)
        .find(|&kib| {
            let _ = std::fs::remove_dir_all(&cache);
            let (code, err) = check(kib, "1");
            code == Some(1) && err.contains(verdict)
        })
        .expect("the cold check of a library of two modules and its root fits under a 6 GB limit");
    // (`-j 8` fits too: a helper thread, 1 GiB of stack, starts only for a bigger load than this)
    for jobs in ["1", "8"] {
        std::fs::remove_file(cache.join("judged")).expect("the run before has left it");
        let (code, err) = check(smallest + 100_000, jobs);
        assert_eq!(
            code,
            Some(1),
            "-j {jobs} under {}: {err}",
            smallest + 100_000
        );
        assert!(
            err.contains(verdict)
                && err.contains("Bad: 2 group(s) reused from records")
                && !err.contains("panicked"),
            "-j {jobs}: {err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `antt <args>` under `ulimit -v <kib>` with `input` on its standard input: its exit code, and
/// what it wrote to stdout and to stderr.
fn under_limit_with_input(kib: u64, args: &[&str], input: &[u8]) -> (Option<i32>, String, String) {
    use std::io::Write;
    let quoted: Vec<String> = std::iter::once(common::antt_program())
        .chain(args.iter().copied())
        .map(|a| format!("'{}'", a.replace('\'', "'\\''")))
        .collect();
