















                        "{} at {} in {}, as {} sees it, from what the warm run handed on: {:?} for {:?} {said:.300?}",
                        "{} at {} in {}, as {} sees it: {status:?} {said:.300?}",
                        "{} {}",
                        (0, cold.records.0)
                        b.module,
                        cold.is_some(),
                        edit.file,
                        edit.kind,
                        edit.kind,
                        edit.kind, edit.site, edit.file, b.module
                        edit.site
                        edit.site,
                        kernel.sort();
                        next.records,
                        warm.is_some(),
                    (statuses, errors, r.said.clone(), kernel)
                    ));
                    ));
                    );
                    // (a text that does not parse, say, is driven by neither)
                    assert_eq!(
                    continue;
                    continue;
                    continue;
                    if std::env::var_os("ANTT_TEST_DRAWS").is_some() {
                    let (statuses, errors) = (r.statuses.clone(), r.errors.clone());
                    let mut kernel = r.kernel.clone();
                    let said = (next.said.iter().zip(&cold.said)).find(|(n, c)| n != c);
                    let said = (warm.said.iter().zip(&cold.said)).find(|(w, c)| w != c);
                    let status = (warm.statuses.iter().zip(&cold.statuses)).find(|(w, c)| w != c);
                    t.undriven += 1;
                    t.wrong.push(format!(
                    t.wrong.push(format!(
                    }
                // (Cold goes first, and writes the imports' checked files anew. Only the warm run is blind, so only the records are.)
                // and the next be poisoned.)
                // no record anew. (A record that was installed is written out again. Were it spoiled on the way, this run would agree
                // What the warm run hands on is as good as what the cold one does: a run from the warm run's packs agrees too, and makes
                assert_eq!(cold.records.1, 0, "a cold run installs nothing");
                crate::incr::NO_READ_IS_ASKED.set(blind);
                crate::incr::NO_READ_IS_ASKED.set(false);
                file: text("file"),
                if *path != edited && !b.reaches.contains(&of.module) {
                if all(&next) != all(cold) || next.records != (0, cold.records.0) {
                if all(warm) != all(cold) {
                kind: text("kind"),
                let (Some(cold), Some(warm)) = (&cold, &warm) else {
                let all = |r: &super::entry::AtTickets| {
                let cold = run(path, src, &[]);
                let next = run(path, src, &warm.packs).expect("what drove once drives again");
                let src = if *path == edited { &after } else { &b.src };
                let warm = run(path, src, &b.packs);
                made: first.records.0,
                module: first.module,
                packs: first.packs,
                range: number("start")..number("end"),
                reaches: first.imported,
                site: text("site"),
                src,
                t.could += b.made;
                t.held += 1;
                t.installed += warm.records.1;
                text: text("text"),
                }
                }
                }
                };
                };
            // with no edit every record is used
            after.replace_range(edit.range.clone(), &edit.text);
            assert_eq!(again.records, all_used, "{}: with no edit", path.display());
            before.insert(path, told);
            Edit {
            false => _ = std::fs::copy(entry.path(), to.join(entry.file_name())).expect("copied"),
            for (path, b) in &before {
            found.push(path);
            let (first, step) = (share * one_in, threads * one_in);
            let again = run(&path, &src, &first.packs).expect("what drove once drives again");
            let all_used = (0, first.records.0);
            let edited = tree.join(&edit.file);
            let first = first.unwrap_or_else(|| panic!("{}: not driven", path.display()));
            let first = run(&path, &src, &[]);
            let mut after = of.src.clone();
            let number = |key: &str| v[key].as_u64().expect("a number") as usize;
            let of = &before[&edited];
            let packs: Vec<&[u8]> = packs.iter().map(Vec::as_slice).collect();
            let src = std::fs::read_to_string(&path).expect("read");
            let text = |key: &str| v[key].as_str().expect("a text").to_string();
            let told = Before {
            let v: serde_json::Value = serde_json::from_str(line).expect("a line is an object");
            std::fs::write(&edited, &after).expect("written");
            std::fs::write(&edited, &of.src).expect("put back");
            std::thread::spawn(move || a_share_of_the_edits(how, first, step, false))
            super::entry::at_tickets(path, src, stack, Some(how), &packs)
            t.kinds.insert(edit.kind.clone());
            t.made += 1;
            texts_under(&path, found);
            true => copy_dir(&entry.path(), &to.join(entry.file_name())),
            }
            }
            };
        "EDITS-UNDER-A-HOST the control: {} edits, {} modules held; warm and cold part in {}: the first: {:.300?}",
        "EDITS-UNDER-A-HOST {how:?}: {} edits of {} kinds; {} modules held warm against cold, {} not driven; {} groups installed of {} that had a record",
        "{} of them:\n{shown:#?}",
        .collect()
        .collect();
        .collect();
        .map(|e| e.expect("an entry").path())
        .map(|line| {
        .map(|share| {
        // (The imports of a driven module are texts, and come from checked files, warm and cold alike. The oracle itself holds those.)
        all.could
        all.could += t.could;
        all.held += t.held;
        all.held,
        all.installed += t.installed;
        all.installed,
        all.kinds.extend(t.kinds);
        all.kinds.len(),
        all.made += t.made;
        all.made,
        all.undriven += t.undriven;
        all.undriven,
        all.wrong.extend(t.wrong);
        all.wrong.is_empty(),
        all.wrong.len()
        copy_dir(&fixture(), &tree);
        for edit in edits().into_iter().skip(first).step_by(step) {
        for path in files {
        if path.is_dir() {
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let entry = entry.expect("an entry");
        let mut before: BTreeMap<PathBuf, Before> = BTreeMap::new();
        let mut files = Vec::new();
        let mut t = Tally::default();
        let own = format!("antt-edits-{}-{how:?}-{first}-{blind}", std::process::id());
        let run = |path: &Path, src: &str, packs: &[Vec<u8>]| {
        let scratch = std::env::temp_dir().join(own);
        let t = share.join().expect("a thread of the test's own");
        let tree = scratch.join("tree");
        match entry.file_type().expect("a kind").is_dir() {
        None => one_in,
        Some(_) => 1,
        super::entry::IMPORTS_FROM.set(None);
        super::entry::IMPORTS_FROM.set(Some(scratch.join("cache")));
        t
        t.held,
        t.made,
        t.wrong.first()
        t.wrong.len(),
        texts_under(&tree.join("src"), &mut files);
        }
        }
        }
        }
        } else if path.extension().is_some_and(|e| e == "antt") {
        })
        })
        };
    (written.lines())
    );
    );
    );
    // (so that it cannot pass by making no edit, or by using no record)
    /// edits made; modules held warm against cold; modules that neither run could drive
    /// groups that the warm runs installed, of those that had a record
    /// the modules that it reaches
    assert!(
    assert!(!t.wrong.is_empty(), "nothing was seen");
    assert!(all.installed * 2 > all.could);
    assert!(all.made > 500 && all.kinds.len() > 35 && all.held > all.made);
    could: usize,
    entries.sort();
    eprintln!(
    eprintln!(
    for entry in std::fs::read_dir(from).expect("a folder") {
    for path in entries {
    for share in shares {
    held: usize,
    installed: usize,
    kinds: std::collections::BTreeSet<String>,
    let blind = std::thread::spawn(|| a_share_of_the_edits(AtTickets::Each, 0, 40, true));
    let mut all = Tally::default();
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a folder"))
    let one_in = match std::env::var_os("ANTT_EDITS_ALL") {
    let shares: Vec<_> = (0..threads)
    let shown: Vec<&String> = all.wrong.iter().take(20).collect();
    let t = blind.join().expect("the runs themselves go through");
    let threads = std::env::var("ANTT_EDITS_THREADS").ok();
    let threads: usize = threads.and_then(|n| n.parse().ok()).unwrap_or(6).max(1);
    let written = std::fs::read_to_string(fixture().join("EDITS.jsonl")).expect("the edits");
    made: usize,
    made: usize,
    module: String,
    packs: Vec<Vec<u8>>,
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr")
    pub file: String,
    pub kind: String,
    pub range: std::ops::Range<usize>,
    pub site: String,
    pub text: String,
    reaches: Vec<String>,
    src: String,
    std::fs::create_dir_all(to).expect("a folder");
    super::with_large_stack(move |stack| {
    the_edits_under_a_host(AtTickets::AllButBodies, 3);
    the_edits_under_a_host(AtTickets::Each, 1);
    the_edits_under_a_host(AtTickets::One, 3);
    the_edits_under_a_host(AtTickets::Ranges, 3);
    undriven: usize,
    wrong: Vec<String>,
    }
    }
    }
    })
    };
#[derive(Default)]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! `crates/antt/tests/incremental_oracle.rs` holds a cached check to a fresh one after each of some sixty kinds of edit, over FILES. A host, such as
//! code (`tests/build.rs`, `tests/entry.rs`). So the edits come here, as data: the oracle writes every edit of its `incr` fixture to the
//! fixture's `EDITS.jsonl`, and holds that file to what it would write today (`the_edits_of_the_fixture_are_written_down`).
//! For each edit, and each module that the edit can reach (the edited one, and those that reach it by their `use` lines): the module is built
//! module that imports another host's (the imports are texts); any tree but the fixture.
//! Rattle, builds its modules through the surface builder, places what it builds as it likes, and leans on the same cache: on the
//! records of its groups. That oracle has no host, and cannot have one: what turns a text into calls of the builder is this crate's own test
//! status, its errors word for word and their places, its place, notes, goals, obligations and steps, and the kernel's items. So must a
//! The incremental oracle's edits, made under a HOST.
//! third run, from what the warm run hands on, which must make no record anew. With no edit every record must be used.
//! through the builder WARM, from the records of the run before the edit, and COLD, from none. The two must agree: each declaration's
//! What it does not hold: a built module's CHECKED FILE after an edit (the driver drives an entry, and not a plug-in's `fill`); a host's
/// ([`crate::incr::NO_READ_IS_ASKED`]).
/// A module of the copy as it was before any edit.
/// An author's right sides under a host's signatures and patterns: Rattle's shape.
/// edits warm and cold part.
/// hour and a half of one processor, which is too much for the whole gate, which runs on trunk after landings: so three of them make every third edit
/// No ticket: a host that places what it builds at ranges of its text.
/// The control: these tests would see a record that is used when it should not be. With no read of a record asked about, in a fortieth of the
/// The edit number `first`, and each `step`th after it. `blind`: after an edit no read of a record is asked about
/// The edits of the fixture, with what the host builds placed as `how` says: every one, or with `one_in` 3 every third. All four ways whole take an
/// there, and every edit where ANTT_EDITS_ALL is set, as the nightly run sets it. (A landing's own gate leaves these tests out:
/// tools/par-tests/landing-skip-tests.txt.) ANTT_EDITS_THREADS threads (6) share the edits, each over a copy of the fixture of its own.
/// What a thread has to say of its share of the edits.
fn a_record_that_is_used_though_what_it_read_has_changed_is_seen() {
fn a_share_of_the_edits(how: AtTickets, first: usize, step: usize, blind: bool) -> Tally {
fn every_edit_with_a_ticket_for_each_place() {
fn every_third_edit_at_ranges_of_a_hosts_text() {
fn every_third_edit_with_one_ticket_for_each_group() {
fn every_third_edit_with_written_bodies_under_tickets() {
fn the_edits_under_a_host(how: AtTickets, one_in: usize) {
pub(super) fn copy_dir(from: &Path, to: &Path) {
pub(super) fn edits() -> Vec<Edit> {
pub(super) fn fixture() -> PathBuf {
pub(super) fn texts_under(dir: &Path, found: &mut Vec<PathBuf>) {
pub(super) struct Edit {
struct Before {
struct Tally {
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use super::build::AtTickets;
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
