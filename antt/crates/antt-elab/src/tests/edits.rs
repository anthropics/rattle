// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The incremental oracle's edits, made under a HOST.
//!
//! `crates/antt/tests/incremental_oracle.rs` holds a cached check to a fresh one after each of some sixty kinds of edit, over FILES. A host, such as
//! Rattle, builds its modules through the surface builder, places what it builds as it likes, and leans on the same cache: on the
//! records of its groups. That oracle has no host, and cannot have one: what turns a text into calls of the builder is this crate's own test
//! code (`tests/build.rs`, `tests/entry.rs`). So the edits come here, as data: the oracle writes every edit of its `incr` fixture to the
//! fixture's `EDITS.jsonl`, and holds that file to what it would write today (`the_edits_of_the_fixture_are_written_down`).
//!
//! For each edit, and each module that the edit can reach (the edited one, and those that reach it by their `use` lines): the module is built
//! through the builder WARM, from the records of the run before the edit, and COLD, from none. The two must agree: each declaration's
//! status, its errors word for word and their places, its place, notes, goals, obligations and steps, and the kernel's items. So must a
//! third run, from what the warm run hands on, which must make no record anew. With no edit every record must be used.
//!
//! What it does not hold: a built module's CHECKED FILE after an edit (the driver drives an entry, and not a plug-in's `fill`); a host's
//! module that imports another host's (the imports are texts); any tree but the fixture.

use super::build::AtTickets;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(super) struct Edit {
    pub kind: String,
    pub site: String,
    pub file: String,
    pub range: std::ops::Range<usize>,
    pub text: String,
}

pub(super) fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr")
}

pub(super) fn edits() -> Vec<Edit> {
    let written = std::fs::read_to_string(fixture().join("EDITS.jsonl")).expect("the edits");
    (written.lines())
        .map(|line| {
            let v: serde_json::Value = serde_json::from_str(line).expect("a line is an object");
            let text = |key: &str| v[key].as_str().expect("a text").to_string();
            let number = |key: &str| v[key].as_u64().expect("a number") as usize;
            Edit {
                kind: text("kind"),
                site: text("site"),
                file: text("file"),
                range: number("start")..number("end"),
                text: text("text"),
            }
        })
        .collect()
}

pub(super) fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a folder");
    for entry in std::fs::read_dir(from).expect("a folder") {
        let entry = entry.expect("an entry");
        match entry.file_type().expect("a kind").is_dir() {
            true => copy_dir(&entry.path(), &to.join(entry.file_name())),
            false => _ = std::fs::copy(entry.path(), to.join(entry.file_name())).expect("copied"),
        }
    }
}

pub(super) fn texts_under(dir: &Path, found: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a folder"))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            texts_under(&path, found);
        } else if path.extension().is_some_and(|e| e == "antt") {
            found.push(path);
        }
    }
}

/// A module of the copy as it was before any edit.
struct Before {
    src: String,
    module: String,
    /// the modules that it reaches
    reaches: Vec<String>,
    packs: Vec<Vec<u8>>,
    made: usize,
}

/// What a thread has to say of its share of the edits.
#[derive(Default)]
struct Tally {
    wrong: Vec<String>,
    kinds: std::collections::BTreeSet<String>,
    /// edits made; modules held warm against cold; modules that neither run could drive
    made: usize,
    held: usize,
    undriven: usize,
    /// groups that the warm runs installed, of those that had a record
    installed: usize,
    could: usize,
}

/// The edits of the fixture, with what the host builds placed as `how` says: every one, or with `one_in` 3 every third. All four ways whole take an
/// hour and a half of one processor, which is too much for the whole gate, which runs on trunk after landings: so three of them make every third edit
/// there, and every edit where ANTT_EDITS_ALL is set, as the nightly run sets it. (A landing's own gate leaves these tests out:
/// tools/par-tests/landing-skip-tests.txt.) ANTT_EDITS_THREADS threads (6) share the edits, each over a copy of the fixture of its own.
fn the_edits_under_a_host(how: AtTickets, one_in: usize) {
    let one_in = match std::env::var_os("ANTT_EDITS_ALL") {
        Some(_) => 1,
        None => one_in,
    };
    let threads = std::env::var("ANTT_EDITS_THREADS").ok();
    let threads: usize = threads.and_then(|n| n.parse().ok()).unwrap_or(6).max(1);
    let shares: Vec<_> = (0..threads)
        .map(|share| {
            let (first, step) = (share * one_in, threads * one_in);
            std::thread::spawn(move || a_share_of_the_edits(how, first, step, false))
        })
        .collect();
    let mut all = Tally::default();
    for share in shares {
        let t = share.join().expect("a thread of the test's own");
        all.wrong.extend(t.wrong);
        all.kinds.extend(t.kinds);
        all.made += t.made;
        all.held += t.held;
        all.undriven += t.undriven;
        all.installed += t.installed;
        all.could += t.could;
    }
    eprintln!(
        "EDITS-UNDER-A-HOST {how:?}: {} edits of {} kinds; {} modules held warm against cold, {} not driven; {} groups installed of {} that had a record",
        all.made,
        all.kinds.len(),
        all.held,
        all.undriven,
        all.installed,
        all.could
    );
    // (so that it cannot pass by making no edit, or by using no record)
    assert!(all.made > 500 && all.kinds.len() > 35 && all.held > all.made);
    assert!(all.installed * 2 > all.could);
    let shown: Vec<&String> = all.wrong.iter().take(20).collect();
    assert!(
        all.wrong.is_empty(),
        "{} of them:\n{shown:#?}",
        all.wrong.len()
    );
}

/// The edit number `first`, and each `step`th after it. `blind`: after an edit no read of a record is asked about
/// ([`crate::incr::NO_READ_IS_ASKED`]).
