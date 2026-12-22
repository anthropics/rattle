






                    &g.data(x).expect("listed").mentions,
                    &g.def(d).expect("listed").mentions,
                    &g.record(r).expect("listed").mentions,
                    continue;
                    datas += 1;
                    g.lookup(&l.name) == Some(d),
                    let d = g.data(x).expect("listed");
                    matches!(g.lookup_data(&l.name), Some(DataName::Record(q)) if q == r),
                    matches!(g.lookup_data(&l.name), Some(DataName::Sort(s)) if s.data == x && s.sort == 0),
                    paths += d.cons.iter().filter(|c| c.path.is_some()).count();
                ),
                ),
                ),
                .digests
                .enumerate()
                .iter()
                .zip(file::messages::<Vec<u8>>(&g, l.item))
                assert!(place(m) < n, "{file}: {} mentions a later item", l.name);
                assert_eq!(sha256(&m), *digest, "{file}: {}, message {k}", l.name);
                assert_eq!(sha256(&m), theirs, "{file}: in {}", d.name);
                if !met.insert(t) {
                ItemRef::Data(x) => (
                ItemRef::Data(x) => {
                ItemRef::Def(_) => defs += 1,
                ItemRef::Def(d) => (
                ItemRef::Record(_) => records += 1,
                ItemRef::Record(r) => (
                let mut m = Vec::new();
                let theirs = antt_text::digest::hash_term(ts, &g, t);
                nodes += 1;
                stream::root(ts, &g, t, &mut m);
                todo.extend(ts.children(t));
                }
                }
            assert!(found, "{file}: the kernel knows {} as another item", l.name);
            assert!(n == 0 || items[n - 1].block < l.block, "{file}: {}", l.name);
            for &m in mentions {
            for (k, (digest, m)) in l
            let (found, mentions) = match l.item {
            let mut met = std::collections::HashSet::new();
            let mut todo: Vec<_> = [Some(d.ty), d.body.term()].into_iter().flatten().collect();
            match l.item {
            while let Some(t) = todo.pop() {
            {
            }
            }
            }
            }
            };
        "{defs} definitions, {datas} data and {records} record declarations, {paths} path constructors"
        assert_eq!(items.len(), g.item_refs().count(), "{file}");
        defs > 2000 && datas > 100 && records > 10 && paths > 10,
        for (n, l) in items.iter().enumerate() {
        for d in g.defs().iter().flatten() {
        for l in lister::list(&g) {
        let items = lister::list(&g);
        let place = |r| items.iter().position(|l| l.item == r).expect("listed");
        let ts = g.terms();
        }
        }
        }
    );
    // (so that the test cannot come to hold nothing of a kind)
    assert!(
    assert!(nodes > 10_000, "only {nodes} nodes");
    for (file, g) in common::sessions() {
    for (file, g) in common::sessions() {
    for (file, g) in common::sessions().step_by(7) {
    h.finish()
    h.update(m);
    let (mut defs, mut datas, mut records, mut paths) = (0, 0, 0, 0);
    let mut h = Sha256::new();
    let mut nodes = 0;
    use antt_terms::globals::DataName;
    }
    }
    }
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! of every accept fixture's session, the prelude's among them; and, for the definitions of every
//! seventh fixture, over every subterm, by that module's public hash of a term.
//! The second writing of the encoding is held to the digests of the first, `antt_text::digest`: over every item
///
///
///
/// mentions only items that stand before it; and no two begin at one place, so that the order does
/// not depend on how a tie is settled.
/// one in which a reader meets every item after what it depends on.
/// SHA-256 of each message is the digest the kernel holds for it.
/// term.
/// The list is complete; each item's name, looked up in the kernel, gives that item; an item
/// The stream of every node that a definition reaches hashes to the kernel's public hash of that
/// This fails if a byte of the stream or of a message's framing is not the kernel's.
/// This fails if a form's record is wrong in a way that some whole item's digest does not show.
/// This fails if the lister leaves an item out, gives one another's name, or the order stops being
fn every_message_hashes_to_the_kernels_digest() {
fn every_subterm_of_a_definition_hashes_as_the_kernel_hashes_it() {
fn sha256(m: &[u8]) -> Digest {
fn the_list_is_whole_and_in_an_order_that_puts_an_item_after_what_it_mentions() {
mod common;
use antt_export::{file, lister, stream};
use antt_terms::globals::ItemRef;
use antt_text::hash::{Digest, Sha256};
}
}
}
}
