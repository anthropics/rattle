// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What no reader of a file can check (`docs/export-format.md`, "What is believed and what is
//! checked"), held to the kernel: each exported file is read back, and the kernel is asked about each
//! item BY ITS NAME, which is another road than the writer's, who goes through the kernel's lists by
//! position.

mod common;

use antt_elab::session::kernel::{core_session, is_clean};
use antt_terms::Globals;
use antt_terms::globals::DataName;
use antt_terms::trust::Admission;
use antt_text::digest::Hashed as _;

/// The kind, the admission and the digests that the kernel has for `name`, and where its block of
/// terms begins and ends.
fn the_kernel_says(g: &Globals, name: &str) -> (u8, Admission, Vec<[u8; 32]>, (u32, u32)) {
    if let Some(id) = g.lookup(name) {
        let d = g.def(id).expect("looked up");
        let digests = [g.iface_hash(id), g.body_hash(id)].map(|h| h.expect("looked up").0);
        let digests = digests.to_vec();
        return (1, d.admission, digests, (d.block.start, d.block.end));
    }
    match g.lookup_data(name) {
        Some(DataName::Sort(s)) => {
            assert_eq!(s.sort, 0, "{name}: an item is named by its first sort");
            let d = g.data(s.data).expect("looked up");
            let hash = g.data_hash(s.data).expect("looked up");
            (2, d.admission, vec![hash.0], (d.block.start, d.block.end))
        }
        Some(DataName::Record(r)) => {
            let hash = g.record_hash(r).expect("looked up");
            let r = g.record(r).expect("looked up");
            (3, r.admission, vec![hash.0], (r.block.start, r.block.end))
        }
        None => panic!("the kernel knows no {name}"),
    }
}

/// Read `g`'s file back and ask the kernel about every item in it.
fn ask(g: &Globals, what: &str) -> usize {
    let file = common::written(g);
    let read = common::reader::read(&file, "a build", "a test");
    assert_eq!(
        read.names.len(),
        g.item_refs().count(),
        "{what}: the file holds every item, once"
    );
    assert_eq!(read.clean, is_clean(&g.trust_report()), "{what}");
    let mut last = None;
    for (k, name) in read.names.iter().enumerate() {
        let (kind, admission, digests, block) = the_kernel_says(g, name);
        // (several definitions can close empty at one place; nothing else can share a pair)
        assert!(
            last < Some(block) || (last == Some(block) && block.0 == block.1 && kind == 1),
            "{what}: {name} stands after an item that the kernel closed later"
        );
        last = Some(block);
        let admission = match admission {
            Admission::Checked => 1,
            Admission::Assumed => 2,
            Admission::Trusted => 3,
        };
        assert_eq!(
            (read.kinds[k], read.admissions[k], &read.digests[k]),
            (kind, admission, &digests),
            "{what}: {name}"
        );
    }
    read.names.len()
}

/// In the file, each name stands with the kind, the admission and the digests that the kernel has
/// for that name; every item is there once; and they stand in the order in which the kernel closed
/// their blocks of terms.
///
/// This fails if the lister, or the loop that writes the file, puts a body under another
/// definition's interface, gives an item another's name, leaves an item out, adds or moves one:
/// slips that leave every digest genuine, so that a reader of the file cannot in general see them.
/// (Every item of these sessions is checked: admissions are the next test's.)
#[test]
fn what_the_file_says_of_a_name_is_what_the_kernel_says() {
    let items: usize = common::sessions().map(|(path, g)| ask(&g, &path)).sum();
    assert!(items > 5000, "only {items} items");
}

/// The same of a session with an assumed definition and of one whose items, one of each kind among
/// them, are on trust.
///
/// This fails, besides, if an item is given another's admission, or one kind's is a constant.
#[test]
