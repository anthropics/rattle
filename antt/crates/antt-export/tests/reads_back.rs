// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The file of every accept fixture's session, taken to pieces by a reader written from
//! `docs/export-format.md` (`common/reader.rs`), which shares no code with the writer.

mod common;

use antt_elab::session::kernel::core_session;

/// Every byte of the file is one that the format's description accounts for; each message hashes to
/// the digest before it; and what no digest covers agrees with what one does, as far as
/// `common/reader.rs` lists at its head.
///
/// This fails if the writer and the description part ways anywhere, if a stream cannot be delimited,
/// or if a name, a mention, a count or a scope beside the messages is not the messages'.
#[test]
fn a_reader_written_from_the_description_takes_every_file_to_pieces() {
    let (mut items, mut nodes, mut back) = (0, 0, 0);
    for (path, g) in common::sessions() {
        let file = common::written(&g);
        let read = std::panic::catch_unwind(|| common::reader::read(&file, "a build", "a test"))
            .unwrap_or_else(|_| panic!("{path}: see above"));
        // (every item was checked, but for a text's axioms, which are assumed; then the session is not clean)
        let axioms = g.trust_report().assumed;
        let assumed: Vec<&String> = (read.names.iter().zip(&read.admissions))
            .filter(|(_, admission)| **admission != 1)
            .map(|(name, _)| name)
            .collect();
        assert!(
            read.clean == axioms.is_empty()
                && read.admissions.iter().all(|&a| a == 1 || a == 2)
                && assumed
                    .iter()
                    .map(|n| n.as_str())
                    .eq(axioms.iter().map(|n| &**n)),
            "{path}"
        );
        items += read.names.len();
        nodes += read.nodes;
        back += read.back_references;
    }
    // (so that the test cannot come to hold nothing)
    assert!(
        items > 5000 && nodes > 100_000 && back > 10_000,
        "{items} items, {nodes} nodes, {back} back-references"
    );
}

/// What `antt print` writes of a core session (`Session::print_all`) reads back as what is stored: the
/// same items in the same order, and every root of each the same TREE. (Binder names and sharing are
/// not compared: the stream has no names, a text no sharing.)
///
/// This fails if the printer spells a term by a shorter form that reads back as another term.
#[test]
fn a_printed_session_reads_back_as_the_same_trees() {
    let (mut roots, mut other) = (0, Vec::new());
    for (path, stored) in common::loaded() {
        let mut again = core_session(antt_terms::StackBudget::UNLIMITED);
        again
            .load(
                &stored
                    .print_all(antt_terms::StackBudget::UNLIMITED)
                    .unwrap(),
            )
            .unwrap_or_else(|e| panic!("{path}: the print is refused: {e}"));
        let read = |s: &antt_text::Session| {
            let file = common::written(s.globals());
            common::reader::read_as_trees(&file, "a build", "a test")
        };
        let (stored, again) = (read(&stored), read(&again));
        assert_eq!(
            (&stored.names, &stored.kinds),
            (&again.names, &again.kinds),
            "{path}"
        );
        for ((name, was), is) in stored.names.iter().zip(&stored.trees).zip(&again.trees) {
            roots += was.len();
            if was != is {
                other.push(format!("{path}: {name}"));
            }
        }
    }
    assert!(roots > 10_000, "only {roots} roots");
    assert!(
        other.is_empty(),
        "printed and read again, these are other trees:\n{}",
