



















                            "{}; on trust {:?}; ids issued {:?}",
                            s.session, s.on_trust, s.ids
                        "library {}, no cache against the reference, cold at -j {reference_threads}",
                        "library {}, {which}, -j {t} against the reference -j {reference_threads}",
                        "library {}, {which}, -j {t} against the reference, cold at -j {reference_threads}",
                        );
                        .cloned()
                        .collect();
                        .filter(|(n, _)| a.verdicts.iter().any(|(m, _)| m == n))
                        a.library
                        a.library
                        a.library
                        first_difference("how it came in: definition", &a.ledger, &b.ledger),
                        first_difference("kernel item", &a.items, &b.items),
                        first_difference("module", &a.modules, &b.modules),
                        first_difference("the session", &session(a), &session(b)),
                        first_difference("what the run rests on", &rests_on(a), &rests_on(b)),
                        first_difference("what the run rests on", &rests_on(a), &rests_on(b)),
                        let whole = format!(
                        vec![("as a whole".to_string(), whole)]
                        with,
                        with,
                        with,
                        with.clone(),
                        with.clone(),
                        with.clone(),
                    "antt-schedule-oracle-{}-{n}-{threads}",
                    "too little was compared: {declarations} declaration(s), {} cache file(s), {cached} module(s) cached by the cold run, {loaded} loaded by the warm one",
                    );
                    );
                    );
                    );
                    );
                    );
                    );
                    );
                    );
                    *now.lock().unwrap() = "the run without a cache";
                    .all(|(_, p)| p.starts_with("exit status Some(0)")),
                    .iter()
                    _ => l,
                    cold.and_then(|c| Ok(vec![c, run(&root, stack, Some((&dir, threads)))?]));
                    differ(
                    differ(
                    differ(
                    differ(
                    differ(
                    differ(
                    differ(with.clone(), first_difference("module", &a.verdicts, &both));
                    let both: Named = (b.verdicts.iter())
                    let session = |s: &Seen| {
                    let with = format!(
                    let with = format!(
                    let with = format!(
                    reference[0].1.len()
                    return Ok(vec![run(&root, stack, None)?]);
                    Some((before, seconds)) if seconds.parse::<f64>().is_ok() => before,
                    std::process::id()
                    };
                "SCHEDULE-ORACLE: `antt check -j {t} {}` says something else than at the reference -j {}: {}",
                "{} is not accepted, so this test compares little:\n{}",
                "{}: the second run over one cache directory loaded nothing, so no warm run is compared:\n{}",
                )
                ));
                *now.lock().unwrap() = "the cold run";
                *now.lock().unwrap() = "the warm run";
                .collect();
                .collect();
                .map(|&t| leg(first + i, root.clone(), Some(t)))
                .map(|&t| s.spawn(move || said(n, root, t)))
                .or_else(|| compare_files(&files[0], &theirs[0]).map(|d| format!("cold: {d}")))
                .or_else(|| compare_files(&files[1], &theirs[1]).map(|d| format!("warm: {d}")))
                .or_else(|| compare_files(&files[2], &theirs[2]).map(|d| format!("holes: {d}")))
                .or_else(|| compare_files(&files[3], &theirs[3]).map(|d| format!("records: {d}")));
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("(no message)");
                both
                d.is_none(),
                d.unwrap_or_default()
                differ(with, compare_files(&r.1, &x.1));
                Err(e) => failures.push(format!("{tag} at -j {t}: {e}")),
                failures.push(format!("{tag}: {with}: {d}"));
                for (a, b) in r.0.iter().zip(&x.0) {
                for (a, b) in reference[0].0.iter().zip(&plain[0].0) {
                for (a, b) in reference[0].0.iter().zip(&x.0) {
                format!(
                let _ = std::fs::remove_dir_all(&dir);
                let _ = std::fs::remove_dir_all(&dir);
                let both =
                let cold = run(&root, stack, Some((&dir, threads)));
                let dir = std::env::temp_dir().join(format!(
                let Some(threads) = threads else {
                let with = format!("{which}, -j {t} against the reference -j {reference_threads}");
                Ok(r) => ok.push((t, r)),
                reference
                reference[0].1
                reference[2].1
                reference[2].1.contains("loaded from the cache"),
                root.display(),
                root.display(),
                root.display(),
                threads[0],
                |l| match l.strip_suffix(" s").and_then(|l| l.rsplit_once(" in ")) {
                }
                }
                }
                },
                };
            "antt-schedule-oracle-{}-{}-{threads}",
            "B",
            "C",
            "compare_files took these for the same: {f:?} and {other:?}"
            "D",
            "exit status {:?} ({})\n{}\n{}",
            "first_difference took these for the same: {a:?} and {other:?}"
            "from t.A use Unit, tt\n\nabbrev pub b : Unit\nb = tt\n",
            "from t.A use Unit, tt\n\nabbrev pub d : Unit\nd = tt\n",
            "from t.A use Unit\nfrom t.B use b\n\nabbrev pub c : Unit\nc = b\n",
            "SCHEDULE-ORACLE: {tag}: {declarations} declaration(s), {} cache file(s), {loaded} module(s) loaded warm",
            "the oracle itself".into(),
            && files.keys().any(|f| f.contains("B.decls")),
            ("cold", cold),
            ("cold, holes allowed", holes),
            ("over records alone", records),
            ("warm", warm),
            ("without a cache", plain),
            (declarations == 0 || reference[0].1.is_empty() || loaded < cached).then(|| {
            (legs.into_iter().map(|l| l.join().expect("a leg"))).collect::<Vec<_>>()
            (root.clone(), leg(first + i, root.clone(), None), counted)
            )
            );
            );
            );
            .collect();
            .collect();
            .display()
            .expect("A's");
            .filter(|l| !l.starts_with("antt: memory is short"))
            .find(|f| f.ends_with("t.A.oantt"))
            .flat_map(|s| s.verdicts.iter().map(|(_, v)| v.lines().count() - 1))
            .keys()
            .lines()
            .map(
            .map(|l| l.split(", in ").next().unwrap_or(l))
            .sum();
            .to_string();
            .unwrap_or(root)
            [after_cold, after_warm, after_holes, after_records],
            all.map(|(which, p)| (which.to_string(), p)).to_vec(),
            antt_terms::with_large_stack(move |stack| {
            assert!(
            assert!(
            assert!(
            c.arg("--allow-holes");
            c.args(["check", "-j", &threads.to_string()]).arg(&root);
            c.env("ANTT_CACHE_DIR", &dir).env_remove("ANTT_CACHE_DEBUG");
            c.output().expect("antt runs")
            common::remove_file(dir.join(file)).expect("removed");
            compare_files(&f, &other).is_some(),
            continue;
            Err(e) => failures.push(format!("{tag} without a cache: {e}")),
            Err(format!("antt PANICKED in {}: {what}", at.lock().unwrap()))
            err.join("\n")
            files_of(&dir),
            first + n
            first_difference("module", &a, &other).is_some(),
            for (which, (r, x)) in ["cold", "warm"].iter().zip(reference.iter().zip(runs)) {
            for (which, x) in ["cold", "warm"].iter().zip(runs) {
            format!("{:?}\n{}", out.status.code(), err.join("\n")),
            ids_used_up[k] += (reference[0].0.iter().map(|s| s.ids[k] - held(s))).sum::<usize>();
            if let Some(d) = d {
            internal::none(internal::in_printed(printed));
            let counted: Vec<_> = (THREADS.iter())
            let d = first_difference("the output", &reference, &printed)
            let held = |s: &Seen| s.items.iter().filter(|i| i.0.starts_with(kind)).count();
            let legs: Vec<_> = (threads.iter())
            let mut c = std::process::Command::new(common::antt_program());
            let what = (panic.downcast_ref::<String>().map(String::as_str))
            match r {
            None => c.arg("--no-cache"),
            Ok(plain) => {
            out.status,
            out.status.code(),
            reference[0].0.iter().map(|s| s.cached).sum(),
            reference[0].1.len()
            reference[1].0.iter().map(|s| s.loaded).sum(),
            return Err("it is not accepted, so this test compares little".into());
            Some(dir) => c.env("ANTT_CACHE_DIR", dir),
            std::process::id(),
            String::from_utf8_lossy(&out.stderr).replace(&format!("cache-{threads}"), "cache");
            String::from_utf8_lossy(&out.stdout),
            }
            }
            }
            }
            }
            })
            }),
         (tests/common/seen.rs) a module in which the kernel refuses a candidate of that kind."
         count (docs/parallelism.md, \"The contract for threads\"): the change under test broke that. To see \
         one pair: ANTT_CACHE_DIR=/tmp/a antt check -j 1 TREE, then the same with another directory and \
         records): {ids_used_up:?}. A 0 means that no candidate of that kind was refused and no item \
         the oracle, or the cache, is broken"
         the other -j (twice each for the warm run); `antt report FILE` gives a declaration's figures.\n{}",
         withdrawn, so comparing id counts tested nothing for that kind. Add to project_with_errors \
        !files.keys().any(|f| f.ends_with("t.B.oantt"))
        "B, which imports A, is to have its records and no artifact: {:?}\n{said}",
        "SCHEDULE-ORACLE: no warm run loaded a module from its cache, so no load was compared: \
        "SCHEDULE-ORACLE: over all the trees, ids that hold no item (definitions, data declarations, \
        "SCHEDULE-ORACLE: {} difference(s). What antt says of a library must not depend on the thread \
        (
        (
        (
        (
        (
        ("A", "pub data Unit : Type 0 where\n  tt : Unit\n"),
        (v.iter().map(|(a, b)| (a.to_string(), b.to_string()))).collect()
        (v.iter().map(|(a, b)| (a.to_string(), b.to_vec()))).collect()
        )
        )
        )
        ));
        ),
        ),
        ),
        );
        );
        );
        );
        );
        .any(|tree| root.ends_with(tree))
        .collect();
        .iter()
        .map(|(i, root)| {
        // "… in 3.41 s" at a line's end
        // (a first run shows where A's artifact goes)
        // (antt's extensions, none enabled, as the command hands them down: a project file enables its own)
        // (every thread count at once)
        // (only the reference is asked: the other legs must match its words below)
        // (the artifacts go, the record packs stay: every group is installed from its record)
        // the cold one cached (which is nothing for a tree whose every module has holes)
        // the comparison is of something: declarations, cache files, and a warm run that loaded what
        // the verdict and the list of axioms: those of the reference's cold run in every run, its own warm one too
        100,
        500,
        ];
        all.push(seen(&project.libraries[lib].name, &checked));
        assert!(
        assert!(
        assert_eq!(compare_files(&files, &their_files), None, "-j {t}");
        assert_eq!(said, theirs, "-j {t}");
        c.arg("check").arg("-j").arg(threads.to_string());
        common::write(root.join(format!("src/{module}.antt")), text).expect("written");
        differ(
        done.unwrap_or_else(|panic| {
        eprintln!(
        errors.clone(),
        errors.clone(),
        errors.join("src-u/L.antt"),
        errors.join("src/F.antt"),
        errors.join("src/X.antt"),
        failures.is_empty(),
        failures.join("\n")
        failures.len(),
        files(&[("a", b"1"), ("b", b"3")]),
        files(&[("a", b"1"), ("c", b"2")]),
        files(&[("a", b"1")]),
        files.keys()
        for (&t, (printed, theirs)) in threads[1..].iter().zip(all) {
        for (&t, r) in THREADS.iter().zip(counted.into_iter().map(join)) {
        for (_, printed) in &reference {
        for (k, kind) in ["definition ", "data ", "record "].iter().enumerate() {
        for (t, runs) in &ok {
        for (t, runs) in &ok[1..] {
        for file in after_warm.keys().filter(|f| !f.ends_with(".decls.oantt")) {
        format!(
        ids_used_up.iter().all(|&n| n > 0),
        if holes {
        if is_accepted_whole(root) && !checked.accepted() {
        if is_accepted_whole(root) {
        internal::none(internal::in_library(&checked));
        let (cached, loaded): (usize, usize) = (
        let (cold, after_cold) = (once(root, threads, Some(&dir), false), files_of(&dir));
        let (holes, after_holes) = (once(root, threads, Some(&dir), true), files_of(&dir));
        let (records, after_records) = (once(root, threads, Some(&dir), false), files_of(&dir));
        let (reference, files) = all.remove(0);
        let (theirs, their_files) = check(t);
        let (warm, after_warm) = (once(root, threads, Some(&dir), false), files_of(&dir));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let all = [
        let at = std::sync::Arc::new(std::sync::Mutex::new("before any run"));
        let checked = antt_elab::session::check_library(&project, lib, opts)?;
        let declarations: usize = (reference[0].0.iter())
        let dir = root.join(format!("cache-{threads}"));
        let dir = std::env::temp_dir().join(format!(
        let done = std::panic::catch_unwind(move || {
        let err =
        let err = String::from_utf8_lossy(&out.stderr);
        let err: Vec<&str> = (err.lines())
        let err: Vec<&str> = err
        let files = files_of(&dir);
        let mut all = std::thread::scope(|s| {
        let mut c = std::process::Command::new(common::antt_program());
        let mut differ = |with: String, d: Option<String>| {
        let mut ok = Vec::new();
        let mut opts = options(stack, cache, false);
        let now = at.clone();
        let of_a = files
        let out = (c.arg(root).env_remove("ANTT_CACHE_DEBUG").output()).expect("antt runs");
        let out = run();
        let plain = join(plain);
        let plain = once(root, threads, None, false);
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let rests_on = |s: &Seen| vec![("as a whole".to_string(), s.rests_on.clone())];
        let run = || {
        let Some((reference_threads, reference)) = ok.first() else {
        let tag = std::fs::canonicalize(&root)
        list(&[("M", "x\ny"), ("N", "z"), ("O", "")]),
        list(&[("M", "x\nY"), ("N", "z")]),
        list(&[("M", "x\ny")]),
        list(&[("M", "x\ny\nw"), ("N", "z")]),
        list(&[("N", "z"), ("M", "x\ny")]),
        loaded_in_all += loaded;
        loaded_in_all > 0 || !failures.is_empty(),
        match dir {
        match plain {
        opts.natives = antt_terms::native::NativeSet::none_of(registry);
        return Err("the project file lists no library under this tree: nothing to compare".into());
        root.join("docs/primer"),
        root.join("docs/primer"),
        root.join("lib"),
        root.join("lib"),
        root.join("lib/src/Sip.antt"),
        root.join("port/cubical"),
        root.join("port/cubical"),
        root.join("port/cubical/src/Cubical/Homotopy/Hopf.antt"),
        run();
        std::fs::create_dir_all(dir.join(of_a).join("x")).expect("a directory");
        vec![root.join("lib/native"), root.join("lib/native-text")],
        vec![root.join("port/collections"), root.join("port/seplogic")],
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        });
        });
        };
        };
        };
        };
    );
    );
    );
    );
    );
    );
    ["lib", "lib/native", "lib/native-text"]
    ] {
    ] {
    ] {
    ];
    ];
    ];
    assert!(
    assert!(
    assert!(
    assert!(
    assert_eq!(compare_files(&f, &f), None);
    assert_eq!(first_difference("module", &a, &a), None);
    cache: Option<(&Path, usize)>,
    common::write(root.join(antt_elab::project::PROJECT_FILE), project).expect("written");
    compare(
    compare(
    for &t in &THREADS[1..] {
    for (module, text) in [
    for (n, root) in roots.iter().enumerate() {
    for (root, plain, counted) in legs {
    for lib in libraries {
    for other in [
    for other in [
    ids_used_up
    if libraries.is_empty() {
    let (mut failures, mut loaded_in_all, mut ids_used_up) = (Vec::new(), 0, [0; 3]);
    let (said, files) = check(THREADS[0]);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(errors);
    let _ = std::fs::remove_dir_all(errors);
    let _ = std::fs::remove_dir_all(errors);
    let _ = std::fs::remove_dir_all(root);
    let a = list(&[("M", "x\ny"), ("N", "z")]);
    let check = |threads: usize| -> (String, BTreeMap<String, Vec<u8>>) {
    let errors = project_with_errors("schedule-oracle");
    let errors = project_with_errors("schedule-oracle-files");
    let errors = project_with_errors("schedule-oracle-trees");
    let f = files(&[("a", b"1"), ("b", b"2")]);
    let files = vec![
    let files = |v: &[(&str, &[u8])]| -> BTreeMap<String, Vec<u8>> {
    let ids_used_up = compare(0, roots);
    let join = |h: std::thread::JoinHandle<Result<Vec<Run>, String>>| h.join().expect("caught");
    let legs: Vec<_> = (roots.iter().enumerate())
    let libraries = own_libraries(root, &project);
    let list = |v: &[(&str, &str)]| -> Named {
    let mut all = Vec::new();
    let mut roots = vec![
    let mut roots = vec![
    let once = |root: &Path, threads: usize, dir: Option<&Path>, holes: bool| -> String {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))?;
    let project = r#"{ "name": "t" }"#;
    let root = antt_root();
    let root = antt_root();
    let root = antt_root();
    let root = antt_root();
    let root = antt_root();
    let root = antt_root();
    let root = std::env::temp_dir().join(format!("antt-unwritable-{}", std::process::id()));
    let roots = vec![root.join("lib/native"), root.join("lib/native-text")];
    let said = |n: usize, root: &Path, threads: usize| -> (Named, [Files; 4]) {
    n: usize,
    Ok((all, cache.map_or_else(BTreeMap::new, |(d, _)| files_of(d))))
    root: &Path,
    root: PathBuf,
    roots.extend(fixture_libraries());
    roots.extend(fixture_libraries());
    stack: antt_terms::StackBudget,
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    std::thread::spawn(move || {
    the_command_says_the_same(200, roots, &THREADS);
    the_command_says_the_same(300, vec![antt_root().join("port/seplogic")], &[1, 8]);
    the_command_says_the_same(400, files, &THREADS);
    the_command_says_the_same(600, roots, &[1, 8]);
    threads: Option<usize>,
    type Files = BTreeMap<String, Vec<u8>>;
    }
    }
    }
    }
    }
    }
    }
    }
    })
    };
    };
    };
    };
    };
#[ignore = "minutes: each cold run elaborates the imports; run with --ignored"]
#[ignore = "minutes: each cold run elaborates the imports; run with --ignored"]
#[path = "common/seen.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> Result<Run, String> {
) -> std::thread::JoinHandle<Result<Vec<Run>, String>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! a cache that is valid for some modules only; the
//! elaborator's name table; the order of definitions against data declarations and records.
//! first wrote.) `CheckOptions` has no thread count outside its cache today. When it gets one, the
//! For each thread count a tree is checked over an empty cache directory of its own (cold) and again
//! messages, step counts, peak bytes, goals and notes; the same kernel items, each kind in the same
//! modules that the cold run elaborated. (In a project of two libraries the second loads what the
//! NOT COVERED: each thread count is tried once, so a rare interleaving can slip through (the pool
//! one stops the build here.
//! order, with the same content hashes, reads and mentions; the same printed lines; the same files in
//! over what that run wrote (warm). All of it runs at once. Each run is compared with the run of the
//! run without a cache belongs at every thread count too: [`options`] names every field, so that a new
//! same kind, cold or warm, at the first thread count. Those two elaborate the same modules and load
//! tests/parallel_oracle.rs, and this test will have to use them);
//! that elaborates declarations will have to offer seeded schedules, as antt-text's does for
//! the cache directory, byte for byte.
//! THE CONTRACT (docs/parallelism.md): what antt says of a library does not depend on how many
//! the same items, that means as many ids left empty by a refused candidate or a withdrawn item.
//! the same ones from the cache, so they must also have issued as many kernel ids ([`Seen::ids`]). With
//! The schedule oracle.
//! The tree is also checked once without a cache and compared with the first cold run, for the
//! threads it is given. The same modules and declarations in the same order with the same verdicts,
/// (As [`the_native_libraries_check_the_same_at_every_thread_count`].)
/// (port/seplogic's project lists collections too. Two thread counts, to keep the test short: the walks
/// `cargo test -p antt --test schedule_oracle -- --ignored`.
/// `lib/native` and `lib/native-text`, which no tree above checks: lib's project file lists neither. Their project files enable native
/// A single file: the modules that its imports reach are walked side by side too.
/// against each other is not compared.) From `-j 2` on the command elaborates a library's modules on
/// another test's), every leg of every tree at once. Panics with every difference found. Returns,
/// back as an error that says which run it was.
/// Compare the trees at `roots` (numbered from `first`, to keep their cache directories apart from
/// extensions, and a module of the first calls `omega`, a tactic that keeps tables for the length of a call. Each lists `std`
/// files after each of those four. (The two streams are captured apart, so their order
/// less the artifacts, and over an empty one again under `--allow-holes`; and the cache directory's
/// none either, at every thread count, though a copy may have elaborated an importer before the
/// One leg of tree number `n`: no cache, or a thread count's cold and warm runs. A panic in it comes
/// ONE module's artifact cannot be written (a directory stands in its place). Its importers then get
/// One run: what it showed of each library, and the cache directory's files afterward.
/// oracle varies the schedule.)
/// original came to write the module's own.
/// summed over the trees, how many definition, data and record ids hold no item after the cold run at
/// The comparing functions see a difference when there is one.
/// the reference thread count.
/// the seconds and the note that the machine is short of memory; without a cache, over an empty cache directory, over what that run wrote, over that
/// The thread counts compared, as `-j` counts them. The first is the reference.
/// thread count compares little.)
/// threads (docs/parallelism.md), which `check_library`, above, never does.
/// too, and each cold run elaborates what it imports of them again, which takes minutes. So no gate runs this:
/// What the command prints, and in what order: exit status, standard output, and standard error less
/// Whether the tree at `root` is one of antt's own libraries, of which every declaration is admitted. (A library that is refused at every
const THREADS: [usize; 4] = [1, 4, 16, 64];
fn an_artifact_that_cannot_be_written_costs_its_importers_theirs_at_every_thread_count() {
fn compare(first: usize, roots: Vec<PathBuf>) -> [usize; 3] {
fn is_accepted_whole(root: &Path) -> bool {
fn leg(
fn run(
fn the_command_says_the_same(first: usize, roots: Vec<PathBuf>, threads: &[usize]) {
fn the_command_says_the_same_at_every_thread_count() {
fn the_command_says_the_same_of_a_file_at_every_thread_count() {
fn the_command_says_the_same_of_the_native_libraries_on_threads() {
fn the_command_says_the_same_of_the_two_large_ports_on_threads() {
fn the_comparisons_see_a_difference() {
fn the_native_libraries_check_the_same_at_every_thread_count() {
fn the_quick_trees_check_the_same_at_every_thread_count() {
fn the_two_large_ports_check_the_same_at_every_thread_count() {
mod common;
mod seen;
type Run = (Vec<Seen>, BTreeMap<String, Vec<u8>>);
use seen::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
