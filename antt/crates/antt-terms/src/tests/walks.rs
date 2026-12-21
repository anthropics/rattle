// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::globals::ItemRef;
use crate::syntax::DefId;
use crate::trace::ReadKind;

/// A read gives back its item and its kind, at the ends of the ids too, and two reads are equal only if both are.
#[test]
fn a_read_holds_its_item_and_its_kind_whole() {
    use crate::syntax::{DataId, RecordId};
    use crate::trace::Read;
    use ReadKind::{Answer, Body, Interface, Rank};
    let mut all = Vec::new();
    for id in [0, 1, 255, 256, (1 << 31) - 1, 1 << 31, u32::MAX] {
        for item in [
            ItemRef::Def(DefId(id)),
            ItemRef::Data(DataId(id)),
            ItemRef::Record(RecordId(id)),
        ] {
            all.extend([Interface, Body, Answer, Rank].map(|kind| (item, kind)));
        }
    }
    let mut task = crate::trace::TaskState::default();
    for &(item, kind) in all.iter().chain(&all) {
        task.record(item, kind);
    }
    let kept = &task.trace().reads;
    assert_eq!(Vec::from_iter(kept.iter().map(|r| (r.item(), r.kind))), all);
    assert_eq!(size_of::<Read>(), 6);
}

/// The walk of all that some roots reach calls its function once for each node, on the same nodes and in the same order,
/// wherever the caller says that the item's own block begins: below all of them, among them, at the youngest, or above it.
#[test]
fn the_walk_of_what_is_reachable_does_not_turn_on_where_the_block_is_said_to_begin() {
    let b = B::new();
    // `shared` is reached more than once from each root, and the roots share `pair`
    let shared = b.t().add(Tm::App(b.ty(0), b.ty(1)));
    let pair = b.t().add(Tm::App(shared, shared));
    let (left, right) = (
        b.t().add(Tm::App(pair, shared)),
        b.t().add(Tm::App(b.ty(2), pair)),
    );
    // (200 nodes more, so that the marks of the younger ones fill several words)
    let tall = (0..200).fold(right, |t, _| b.t().add(Tm::App(t, shared)));
    let walk = |low: u32, roots: [TmId; 2]| {
        let mut met = Vec::new();
        (b.t()).for_each_reachable_mostly_from(low, &roots, |t, _| met.push(t));
        met
    };
