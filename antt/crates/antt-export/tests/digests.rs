// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The second writing of the encoding is held to the digests of the first, `antt_text::digest`: over every item
//! of every accept fixture's session, the prelude's among them; and, for the definitions of every
//! seventh fixture, over every subterm, by that module's public hash of a term.

mod common;

use antt_export::{file, lister, stream};
use antt_terms::globals::ItemRef;
use antt_text::hash::{Digest, Sha256};

fn sha256(m: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(m);
    h.finish()
}

/// SHA-256 of each message is the digest the kernel holds for it.
///
/// This fails if a byte of the stream or of a message's framing is not the kernel's.
#[test]
fn every_message_hashes_to_the_kernels_digest() {
    let (mut defs, mut datas, mut records, mut paths) = (0, 0, 0, 0);
    for (file, g) in common::sessions() {
        for l in lister::list(&g) {
            for (k, (digest, m)) in l
                .digests
                .iter()
                .zip(file::messages::<Vec<u8>>(&g, l.item))
                .enumerate()
            {
                assert_eq!(sha256(&m), *digest, "{file}: {}, message {k}", l.name);
            }
            match l.item {
                ItemRef::Def(_) => defs += 1,
                ItemRef::Record(_) => records += 1,
                ItemRef::Data(x) => {
                    datas += 1;
                    let d = g.data(x).expect("listed");
                    paths += d.cons.iter().filter(|c| c.path.is_some()).count();
                }
            }
        }
    }
    // (so that the test cannot come to hold nothing of a kind)
    assert!(
        defs > 2000 && datas > 100 && records > 10 && paths > 10,
        "{defs} definitions, {datas} data and {records} record declarations, {paths} path constructors"
    );
}

/// The stream of every node that a definition reaches hashes to the kernel's public hash of that
/// term.
///
/// This fails if a form's record is wrong in a way that some whole item's digest does not show.
#[test]
fn every_subterm_of_a_definition_hashes_as_the_kernel_hashes_it() {
