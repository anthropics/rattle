








                                "first difference at line {k}:\n  -j 1:  {}\n  other: {}",
                                other.lines().nth(k).unwrap_or("")
                                sequential.lines().nth(k).unwrap_or(""),
                            )
                            format!(
                        "{} on {} thread(s) under {schedule:?}: {line}",
                        .lines()
                        .map_or("(length differs)".to_string(), |k| {
                        .position(|(a, b)| a != b)
                        .zip(other.lines())
                        f.display(),
                        failures,
                        max_pause_micros: 0,
                        max_pause_micros: 200,
                        max_pause_micros: 50,
                        pool.helpers() + 1
                        seed: 0x9e37_79b9,
                        seed: 1,
                        seed: 42,
                        });
                    &six,
                    &sixteen,
                    &three,
                    )
                    .unwrap();
                    let line = sequential
                    Schedule::Chaos {
                    Schedule::Chaos {
                    Schedule::Chaos {
                    writeln!(
                    },
                    },
                    },
                "  nf {:?}",
                &t.name,
                &t.store_census
                (
                (
                (
                (&sixteen, Schedule::Fifo),
                (&three, Schedule::Fifo),
                ),
                ),
                ),
                if other != sequential {
                let other = observe(&src, pool, schedule, stack);
                out,
                session.normal_form(&d.name, core_text::BY)
                sorted(&t.bodies),
                sorted(&t.interfaces),
                t.peak_store_bytes,
                t.steps,
                }
            "data {} {:?} {:?} {:?}",
            "def {} {iface_hash:?} {body_hash:?} {:?} {:?}",
            "record {} {:?} {:?} {:?}",
            )
            ))
            .collect::<Vec<_>>()
            .globals()
            .is_prelude(antt_terms::syntax::DefId(i as u32))
            .iter()
            .map(|t| (
            .timings()
            .unwrap();
            ];
            d.mentions
            d.mentions
            d.mentions
            d.name,
            d.name,
            d.sorts[0].name,
            for (pool, schedule) in others {
            let others = [
            let sequential = observe(&src, &alone, Schedule::Fifo, stack);
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            out,
            out,
            out,
            out.push(p);
            reads(&d.trace),
            reads(&d.trace),
            reads(&d.trace),
            session.globals().body_hash(id),
            session.globals().data_hash(d.id).expect("held"),
            session.globals().iface_hash(id),
            session.globals().record_hash(d.id).expect("held"),
            walk(&p, out);
            writeln!(
            }
        "a schedule changed something observable:\n{failures}"
        "fixture tree not found from {}",
        "timed {:?}",
        )
        )
        )
        );
        .defs()
        .enumerate()
        .filter_map(|(i, d)| Some((i, d?)))
        .globals()
        .iter()
        .unwrap();
        .unwrap();
        .unwrap();
        // load, for session after session, is itself part of what is under test
        // the pools are made once and serve every file: the same threads checking load after
        Err(e) => writeln!(out, "err: {e}").unwrap(),
        failures
        failures.is_empty(),
        files.len() > 100,
        for f in &files {
        if !session
        if p.is_dir() {
        let (iface_hash, body_hash) = (
        let alone = Pool::new(0);
        let id = antt_terms::syntax::DefId(i as u32);
        let mut failures = String::new();
        let six = Pool::new(5);
        let sixteen = Pool::new(15);
        let three = Pool::new(2);
        Ok(o) => writeln!(out, "ok: {o:?}").unwrap(),
        out,
        return;
        root.display()
        session
        writeln!(
        writeln!(
        writeln!(
        {
        }
        }
        }
        } else if p.extension().is_some_and(|e| e == "antt") {
    )
    );
    );
    .unwrap();
    // admitted items only)
    // and bench/cross/ (the cross-system comparison's inputs: Church numerals to ten million) likewise
    // bytes are a function of its check, not of when it ran (a stack-refused item's would not be
    // every --timings column but the microseconds: an admitted item's steps and peak store
    // left out: the full normal forms of their definitions overflow a debug build's stack
    // — they are the count and the store's size when the probe fired — but timings record
    all
    all.sort();
    assert!(
    assert!(
    entries.sort();
    files.retain(|f| !f.ends_with("nat-rec.core.antt") && !f.ends_with("negpath.core.antt"));
    files.retain(|f| !f.starts_with(&cross));
    for (i, d) in session
    for d in session.globals().datas().iter().flatten() {
    for d in session.globals().records().iter().flatten() {
    for p in entries {
    let cross = root.join("bench").join("cross");
    let failures = antt_terms::with_large_stack(move |stack| {
    let mut all = Vec::from_iter(reads);
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    let mut files = Vec::new();
    let mut out = String::new();
    let mut session = core_text::session(stack);
    let Ok(entries) = std::fs::read_dir(dir) else {
    let root = antt_root();
    match session.load_on(src, pool, schedule) {
    out
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    sorted(trace.reads.iter().map(|r| (r.item(), r.kind)))
    walk(&root.join("bench"), &mut files);
    walk(&root.join("fixtures"), &mut files);
    writeln!(
    writeln!(out, "refs {:?}", session.refs()).unwrap();
    {
    }
    }
    }
    }
    }
    });
    };
#[path = "common/core_text.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and error text, every admitted item's content hashes and dependency trace, every definition's
//! duplicate decided by who got there first).
//! normal form, and the refs the editor sees — on every fixture, the benchmark files and the
//! random pause before each check, several seeds) must be observationally identical — outcome
//! ready item, and on several threads under a CHAOS schedule (a random ready item each time, a
//! that nothing else leaks through (a scratch handle published, an id minted by arrival, a
//! The parallel checker's determinism oracle (`docs/parallelism.md`, stage two): a file loaded
//! with its checking phase on ONE thread in file order, on several threads taking the lowest
//! workload library. The schedule decides only WHEN each item's check runs; this is the test
/// `stack` is the calling thread's stack budget (the pool's threads have their own): a normal form
/// Everything observable about loading `src` on `pool` under `schedule`.
/// In order: a kernel gives what a check read as a set.
/// no file.
/// too deep to take is then an `Err` among what is observed, and not a stack overflow, which names
fn antt_root() -> PathBuf {
fn every_schedule_gives_the_sequential_observations() {
fn observe(src: &str, pool: &Pool, schedule: Schedule, stack: StackBudget) -> String {
fn reads(trace: &Trace) -> Vec<(ItemRef, ReadKind)> {
fn sorted<X: Ord>(reads: impl IntoIterator<Item = X>) -> Vec<X> {
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
mod core_text;
use antt_terms::globals::ItemRef;
use antt_terms::StackBudget;
use antt_terms::trace::{ReadKind, Trace};
use antt_text::digest::HashedAsStored as _;
use antt_text::{Pool, Schedule};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
}
}
}
}
}
}
