






            b.g.reserve(0);
            ID_END.set(MAX_IDS);
            next_id(len);
        (1 << 32) + 7,
        1 << 32,
        add(&mut b, "a");
        add(&mut b, "b");
        assert_eq!(b.g.reserve(0), end - 2);
        b.on_trust(PreparedItem::Def(item));
        fn drop(&mut self) {
        let item = b.g.prepare_definition(x, &[], ty, body);
        MAX_IDS as usize,
        refused_at(end, || {
        refused_at(had + 3, || add(&mut b, "c"));
        refused_at(MAX_IDS, || {
        u32::MAX as usize,
        usize::MAX,
        }
        });
        });
    // nothing was written: the session goes on, and the name is free
    ] {
    add(&mut b, "c");
    assert_eq!((e.resource, e.limit), (Resource::Ids, u64::from(end)));
    assert_eq!(b.g.lookup("c").map(|it| it.0), Some(had + 2));
    assert_eq!(next_id(0), 0);
    assert_eq!(next_id(MAX_IDS as usize - 1), MAX_IDS - 1);
    ending_at(end, || {
    ending_at(had + 3, || {
    f()
    for len in [
    ID_END.set(end);
    impl Drop for Back {
    let (ty, body) = (b.ty(1), b.ty(0));
    let _back = Back;
    let add = |b: &mut B, x| {
    let b = B::new();
    let e = catch_resource_limit(f).expect_err("the list passed the end of its ids");
    let end = b.g.reserve(0) + 3;
    let had = b.g.defs().len() as u32;
    let mut b = B::new();
    struct Back;
    }
    }
    });
    });
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lists that name their entries by `u32` ids (`store::table::next_id`) refuse at the ids' end, and hand no id out twice.
//! No test can fill 2³² entries, so each lowers the end on its own thread (`ID_END`). One reads the real end.
/// `f` ends at the ids' end, `end`.
/// Run `f` with the ids ending at `end` on this thread, and put the real end back.
/// The session's own ids.
fn definitions() {
fn reserved_ids() {
fn the_real_end_is_below_the_u32_space() {
pub(super) fn ending_at<R>(end: u32, f: impl FnOnce() -> R) -> R {
pub(super) fn refused_at(end: u32, f: impl FnOnce()) {
use crate::store::table::{ID_END, MAX_IDS, next_id};
use crate::store::{Resource, catch_resource_limit};
use super::*;
}
}
}
}
}
