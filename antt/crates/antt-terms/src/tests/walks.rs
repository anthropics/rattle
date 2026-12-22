




            "from {low}"
            .all(|t| plain.contains(t))
            .iter()
            all.extend([Interface, Body, Answer, Rank].map(|kind| (item, kind)));
            ItemRef::Data(DataId(id)),
            ItemRef::Def(DefId(id)),
            ItemRef::Record(RecordId(id)),
            walk(low, [tall, left]),
            walk(u32::MAX, [tall, left]),
        "the same run is issued again with other contents"
        (b.t()).for_each_reachable_mostly_from(low, &roots, |t, _| met.push(t));
        );
        // (the youngest root first)
        [shared, pair, left, right, tall]
        ] {
        assert_eq!(
        assert_eq!(walked(low), plain, "from {low}");
        b.t().add(Tm::App(b.ty(2), pair)),
        b.t().add(Tm::App(pair, shared)),
        b.t().args(&[older, later]),
        for item in [
        let mut met = Vec::new();
        met
        run,
        task.record(item, kind);
        }
    (node, later)
    );
    );
    );
    // (200 nodes more, so that the marks of the younger ones fill several words)
    // `shared` is reached more than once from each root, and the roots share `pair`
    assert!(
    assert!(plain.len() > 200);
    assert!(sorted.windows(2).all(|w| w[0] != w[1]), "a node met twice");
    assert_eq!(
    assert_eq!(size_of::<Read>(), 6);
    assert_eq!(Vec::from_iter(kept.iter().map(|r| (r.item(), r.kind))), all);
    b.g.discard_open_terms();
    b.t().cut_argument_runs_from(run);
    drop(b.g.prepare_definition("A", &[], ty, bad));
    for &(item, kind) in all.iter().chain(&all) {
    for id in [0, 1, 255, 256, (1 << 31) - 1, 1 << 31, u32::MAX] {
    for low in (lows.into_iter()).chain(from_right.map(|n| at(right) + n)) {
    let (at, from_right) = (|t: TmId| t.index(), [0, 31, 32, 33, 63, 64, 65, 128]);
    let (bad, _) = a_node_made_to_name_a_later_term(&b);
    let (left, right) = (
    let b = B::new();
    let kept = &task.trace().reads;
    let later = b.t().add(Tm::I1);
    let lows = [0, at(shared), at(pair), at(left), at(tall), at(tall) + 1];
    let mut all = Vec::new();
    let mut b = B::new();
    let mut sorted = plain.clone();
    let mut task = crate::trace::TaskState::default();
    let node = b.t().add(Tm::Sys(run));
    let older = b.t().add(Tm::I0);
    let pair = b.t().add(Tm::App(shared, shared));
    let plain = walked(u32::MAX);
    let run = b.t().args(&[older, older]);
    let shared = b.t().add(Tm::App(b.ty(0), b.ty(1)));
    let tall = (0..200).fold(right, |t, _| b.t().add(Tm::App(t, shared)));
    let ty = b.ty(0);
    let walk = |low: u32, roots: [TmId; 2]| {
    let walked = |low: u32| walk(low, [left, tall]);
    sorted.sort_unstable();
    use crate::syntax::{DataId, RecordId};
    use crate::trace::Read;
    use ReadKind::{Answer, Body, Interface, Rank};
    }
    }
    }
    };
#[should_panic(expected = "which is not an OLDER term")]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A read gives back its item and its kind, at the ends of the ids too, and two reads are equal only if both are.
/// A root below the open segment that names a later term is refused when it is prepared.
/// An honest node whose run is cut away under it and filled again, naming a later node (done on the
/// one.
/// table itself: no public call cuts a run under a node it keeps). Returns the node and the later
/// The walk of all that some roots reach calls its function once for each node, on the same nodes and in the same order,
/// wherever the caller says that the item's own block begins: below all of them, among them, at the youngest, or above it.
fn a_node_made_to_name_a_later_term(b: &B) -> (TmId, TmId) {
fn a_read_holds_its_item_and_its_kind_whole() {
fn a_root_below_the_segment_that_names_a_later_term_is_refused() {
fn the_walk_of_what_is_reachable_does_not_turn_on_where_the_block_is_said_to_begin() {
use crate::globals::ItemRef;
use crate::syntax::DefId;
use crate::trace::ReadKind;
use super::*;
}
}
}
}
