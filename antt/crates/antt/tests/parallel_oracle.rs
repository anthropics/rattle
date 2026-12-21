// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parallel checker's determinism oracle (`docs/parallelism.md`, stage two): a file loaded
//! with its checking phase on ONE thread in file order, on several threads taking the lowest
//! ready item, and on several threads under a CHAOS schedule (a random ready item each time, a
//! random pause before each check, several seeds) must be observationally identical — outcome
//! and error text, every admitted item's content hashes and dependency trace, every definition's
//! normal form, and the refs the editor sees — on every fixture, the benchmark files and the
//! workload library. The schedule decides only WHEN each item's check runs; this is the test
//! that nothing else leaks through (a scratch handle published, an id minted by arrival, a
//! duplicate decided by who got there first).

#[path = "common/core_text.rs"]
mod core_text;

use antt_terms::StackBudget;
use antt_terms::globals::ItemRef;
use antt_terms::trace::{ReadKind, Trace};
use antt_text::digest::HashedAsStored as _;
use antt_text::{Pool, Schedule};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn antt_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt") {
            out.push(p);
        }
    }
}

/// In order: a kernel gives what a check read as a set.
fn sorted<X: Ord>(reads: impl IntoIterator<Item = X>) -> Vec<X> {
    let mut all = Vec::from_iter(reads);
    all.sort();
    all
}

fn reads(trace: &Trace) -> Vec<(ItemRef, ReadKind)> {
    sorted(trace.reads.iter().map(|r| (r.item(), r.kind)))
}

/// Everything observable about loading `src` on `pool` under `schedule`.
/// `stack` is the calling thread's stack budget (the pool's threads have their own): a normal form
/// too deep to take is then an `Err` among what is observed, and not a stack overflow, which names
/// no file.
fn observe(src: &str, pool: &Pool, schedule: Schedule, stack: StackBudget) -> String {
    let mut session = core_text::session(stack);
    let mut out = String::new();
    match session.load_on(src, pool, schedule) {
        Ok(o) => writeln!(out, "ok: {o:?}").unwrap(),
        Err(e) => writeln!(out, "err: {e}").unwrap(),
    }
    for (i, d) in session
        .globals()
        .defs()
        .iter()
        .enumerate()
        .filter_map(|(i, d)| Some((i, d?)))
    {
        let id = antt_terms::syntax::DefId(i as u32);
        let (iface_hash, body_hash) = (
            session.globals().iface_hash(id),
            session.globals().body_hash(id),
        );
        writeln!(
            out,
            "def {} {iface_hash:?} {body_hash:?} {:?} {:?}",
            d.name,
            reads(&d.trace),
            d.mentions
        )
        .unwrap();
        if !session
            .globals()
            .is_prelude(antt_terms::syntax::DefId(i as u32))
        {
            writeln!(
                out,
                "  nf {:?}",
                session.normal_form(&d.name, core_text::BY)
            )
            .unwrap();
        }
    }
    for d in session.globals().datas().iter().flatten() {
        writeln!(
            out,
            "data {} {:?} {:?} {:?}",
            d.sorts[0].name,
            session.globals().data_hash(d.id).expect("held"),
            reads(&d.trace),
            d.mentions
        )
        .unwrap();
    }
    for d in session.globals().records().iter().flatten() {
        writeln!(
            out,
            "record {} {:?} {:?} {:?}",
            d.name,
            session.globals().record_hash(d.id).expect("held"),
