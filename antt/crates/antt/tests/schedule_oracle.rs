// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The schedule oracle.
//!
//! THE CONTRACT (docs/parallelism.md): what antt says of a library does not depend on how many
//! threads it is given. The same modules and declarations in the same order with the same verdicts,
//! messages, step counts, peak bytes, goals and notes; the same kernel items, each kind in the same
//! order, with the same content hashes, reads and mentions; the same printed lines; the same files in
//! the cache directory, byte for byte.
//!
//! For each thread count a tree is checked over an empty cache directory of its own (cold) and again
//! over what that run wrote (warm). All of it runs at once. Each run is compared with the run of the
//! same kind, cold or warm, at the first thread count. Those two elaborate the same modules and load
//! the same ones from the cache, so they must also have issued as many kernel ids ([`Seen::ids`]). With
//! the same items, that means as many ids left empty by a refused candidate or a withdrawn item.
//!
//! The tree is also checked once without a cache and compared with the first cold run, for the
//! modules that the cold run elaborated. (In a project of two libraries the second loads what the
//! first wrote.) `CheckOptions` has no thread count outside its cache today. When it gets one, the
//! run without a cache belongs at every thread count too: [`options`] names every field, so that a new
//! one stops the build here.
//!
//! NOT COVERED: each thread count is tried once, so a rare interleaving can slip through (the pool
//! that elaborates declarations will have to offer seeded schedules, as antt-text's does for
//! tests/parallel_oracle.rs, and this test will have to use them);
//! a cache that is valid for some modules only; the
//! elaborator's name table; the order of definitions against data declarations and records.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[path = "common/seen.rs"]
mod seen;
use seen::*;

/// The thread counts compared, as `-j` counts them. The first is the reference.
const THREADS: [usize; 4] = [1, 4, 16, 64];

/// One run: what it showed of each library, and the cache directory's files afterward.
type Run = (Vec<Seen>, BTreeMap<String, Vec<u8>>);

fn run(
    root: &Path,
    stack: antt_terms::StackBudget,
    cache: Option<(&Path, usize)>,
) -> Result<Run, String> {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))?;
    let libraries = own_libraries(root, &project);
    if libraries.is_empty() {
        return Err("the project file lists no library under this tree: nothing to compare".into());
    }
    let mut all = Vec::new();
    for lib in libraries {
        let mut opts = options(stack, cache, false);
        // (antt's extensions, none enabled, as the command hands them down: a project file enables its own)
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        opts.natives = antt_terms::native::NativeSet::none_of(registry);
        let checked = antt_elab::session::check_library(&project, lib, opts)?;
        if is_accepted_whole(root) && !checked.accepted() {
            return Err("it is not accepted, so this test compares little".into());
        }
        internal::none(internal::in_library(&checked));
        all.push(seen(&project.libraries[lib].name, &checked));
    }
    Ok((all, cache.map_or_else(BTreeMap::new, |(d, _)| files_of(d))))
}

/// Whether the tree at `root` is one of antt's own libraries, of which every declaration is admitted. (A library that is refused at every
/// thread count compares little.)
fn is_accepted_whole(root: &Path) -> bool {
    ["lib", "lib/native", "lib/native-text"]
        .iter()
        .any(|tree| root.ends_with(tree))
}

/// One leg of tree number `n`: no cache, or a thread count's cold and warm runs. A panic in it comes
/// back as an error that says which run it was.
fn leg(
    n: usize,
    root: PathBuf,
    threads: Option<usize>,
) -> std::thread::JoinHandle<Result<Vec<Run>, String>> {
    std::thread::spawn(move || {
        let at = std::sync::Arc::new(std::sync::Mutex::new("before any run"));
        let now = at.clone();
        let done = std::panic::catch_unwind(move || {
            antt_terms::with_large_stack(move |stack| {
                let Some(threads) = threads else {
                    *now.lock().unwrap() = "the run without a cache";
                    return Ok(vec![run(&root, stack, None)?]);
                };
                let dir = std::env::temp_dir().join(format!(
                    "antt-schedule-oracle-{}-{n}-{threads}",
                    std::process::id()
                ));
                let _ = std::fs::remove_dir_all(&dir);
                *now.lock().unwrap() = "the cold run";
                let cold = run(&root, stack, Some((&dir, threads)));
                *now.lock().unwrap() = "the warm run";
                let both =
                    cold.and_then(|c| Ok(vec![c, run(&root, stack, Some((&dir, threads)))?]));
                let _ = std::fs::remove_dir_all(&dir);
                both
            })
        });
        done.unwrap_or_else(|panic| {
            let what = (panic.downcast_ref::<String>().map(String::as_str))
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("(no message)");
            Err(format!("antt PANICKED in {}: {what}", at.lock().unwrap()))
        })
    })
}

/// Compare the trees at `roots` (numbered from `first`, to keep their cache directories apart from
/// another test's), every leg of every tree at once. Panics with every difference found. Returns,
/// summed over the trees, how many definition, data and record ids hold no item after the cold run at
/// the reference thread count.
fn compare(first: usize, roots: Vec<PathBuf>) -> [usize; 3] {
    let legs: Vec<_> = (roots.iter().enumerate())
        .map(|(i, root)| {
            let counted: Vec<_> = (THREADS.iter())
                .map(|&t| leg(first + i, root.clone(), Some(t)))
                .collect();
            (root.clone(), leg(first + i, root.clone(), None), counted)
        })
        .collect();
    let join = |h: std::thread::JoinHandle<Result<Vec<Run>, String>>| h.join().expect("caught");
    let (mut failures, mut loaded_in_all, mut ids_used_up) = (Vec::new(), 0, [0; 3]);
    for (root, plain, counted) in legs {
        let tag = std::fs::canonicalize(&root)
            .unwrap_or(root)
            .display()
            .to_string();
        let plain = join(plain);
        let mut ok = Vec::new();
        for (&t, r) in THREADS.iter().zip(counted.into_iter().map(join)) {
            match r {
                Ok(r) => ok.push((t, r)),
                Err(e) => failures.push(format!("{tag} at -j {t}: {e}")),
            }
        }
        let Some((reference_threads, reference)) = ok.first() else {
            continue;
        };
        let mut differ = |with: String, d: Option<String>| {
            if let Some(d) = d {
                failures.push(format!("{tag}: {with}: {d}"));
            }
        };
        // the comparison is of something: declarations, cache files, and a warm run that loaded what
        // the cold one cached (which is nothing for a tree whose every module has holes)
        let declarations: usize = (reference[0].0.iter())
            .flat_map(|s| s.verdicts.iter().map(|(_, v)| v.lines().count() - 1))
            .sum();
        let (cached, loaded): (usize, usize) = (
            reference[0].0.iter().map(|s| s.cached).sum(),
            reference[1].0.iter().map(|s| s.loaded).sum(),
        );
        differ(
            "the oracle itself".into(),
            (declarations == 0 || reference[0].1.is_empty() || loaded < cached).then(|| {
                format!(
                    "too little was compared: {declarations} declaration(s), {} cache file(s), {cached} module(s) cached by the cold run, {loaded} loaded by the warm one",
                    reference[0].1.len()
                )
            }),
        );
        loaded_in_all += loaded;
        for (k, kind) in ["definition ", "data ", "record "].iter().enumerate() {
            let held = |s: &Seen| s.items.iter().filter(|i| i.0.starts_with(kind)).count();
            ids_used_up[k] += (reference[0].0.iter().map(|s| s.ids[k] - held(s))).sum::<usize>();
        }
        // the verdict and the list of axioms: those of the reference's cold run in every run, its own warm one too
        let rests_on = |s: &Seen| vec![("as a whole".to_string(), s.rests_on.clone())];
        for (t, runs) in &ok {
            for (which, x) in ["cold", "warm"].iter().zip(runs) {
                for (a, b) in reference[0].0.iter().zip(&x.0) {
                    let with = format!(
                        "library {}, {which}, -j {t} against the reference, cold at -j {reference_threads}",
                        a.library
                    );
                    differ(
                        with,
                        first_difference("what the run rests on", &rests_on(a), &rests_on(b)),
                    );
                }
            }
        }
        for (t, runs) in &ok[1..] {
            for (which, (r, x)) in ["cold", "warm"].iter().zip(reference.iter().zip(runs)) {
                for (a, b) in r.0.iter().zip(&x.0) {
                    let with = format!(
                        "library {}, {which}, -j {t} against the reference -j {reference_threads}",
                        a.library
                    );
                    differ(
                        with.clone(),
                        first_difference("module", &a.modules, &b.modules),
                    );
                    differ(
                        with.clone(),
                        first_difference("kernel item", &a.items, &b.items),
                    );
                    differ(
                        with.clone(),
                        first_difference("how it came in: definition", &a.ledger, &b.ledger),
                    );
                    let session = |s: &Seen| {
                        let whole = format!(
                            "{}; on trust {:?}; ids issued {:?}",
                            s.session, s.on_trust, s.ids
                        );
                        vec![("as a whole".to_string(), whole)]
                    };
                    differ(
                        with,
                        first_difference("the session", &session(a), &session(b)),
                    );
                }
                let with = format!("{which}, -j {t} against the reference -j {reference_threads}");
                differ(with, compare_files(&r.1, &x.1));
            }
        }
        match plain {
            Err(e) => failures.push(format!("{tag} without a cache: {e}")),
            Ok(plain) => {
                for (a, b) in reference[0].0.iter().zip(&plain[0].0) {
                    let with = format!(
                        "library {}, no cache against the reference, cold at -j {reference_threads}",
                        a.library
                    );
                    let both: Named = (b.verdicts.iter())
                        .filter(|(n, _)| a.verdicts.iter().any(|(m, _)| m == n))
                        .cloned()
                        .collect();
                    differ(with.clone(), first_difference("module", &a.verdicts, &both));
                    differ(
                        with,
                        first_difference("what the run rests on", &rests_on(a), &rests_on(b)),
                    );
                }
            }
        }
        eprintln!(
            "SCHEDULE-ORACLE: {tag}: {declarations} declaration(s), {} cache file(s), {loaded} module(s) loaded warm",
            reference[0].1.len()
        );
    }
    assert!(
        loaded_in_all > 0 || !failures.is_empty(),
        "SCHEDULE-ORACLE: no warm run loaded a module from its cache, so no load was compared: \
         the oracle, or the cache, is broken"
    );
    assert!(
        failures.is_empty(),
        "SCHEDULE-ORACLE: {} difference(s). What antt says of a library must not depend on the thread \
         count (docs/parallelism.md, \"The contract for threads\"): the change under test broke that. To see \
         one pair: ANTT_CACHE_DIR=/tmp/a antt check -j 1 TREE, then the same with another directory and \
         the other -j (twice each for the warm run); `antt report FILE` gives a declaration's figures.\n{}",
        failures.len(),
        failures.join("\n")
    );
    ids_used_up
}

#[test]
fn the_quick_trees_check_the_same_at_every_thread_count() {
    let root = antt_root();
    let errors = project_with_errors("schedule-oracle-trees");
    let mut roots = vec![
        root.join("lib"),
        root.join("port/cubical"),
        root.join("docs/primer"),
        errors.clone(),
    ];
    roots.extend(fixture_libraries());
    let ids_used_up = compare(0, roots);
    let _ = std::fs::remove_dir_all(errors);
    assert!(
        ids_used_up.iter().all(|&n| n > 0),
        "SCHEDULE-ORACLE: over all the trees, ids that hold no item (definitions, data declarations, \
         records): {ids_used_up:?}. A 0 means that no candidate of that kind was refused and no item \
         withdrawn, so comparing id counts tested nothing for that kind. Add to project_with_errors \
         (tests/common/seen.rs) a module in which the kernel refuses a candidate of that kind."
    );
}

