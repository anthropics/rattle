// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller of `Terms::draft` and `Terms::write_draft` cannot do to the arena.

use crate::syntax::{ArenaCapacity, ConRef, DataId, Draft, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn refused<T>(work: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(work)).is_err()
}

fn con(ts: &Terms, to: &mut Draft, args: &[TmId]) -> TmId {
    let (data, args) = (DataId(0), ts.draft_args(to, args));
    ts.draft(to, Tm::Con(ConRef { data, con: 0 }, args))
}

fn names_older_nodes(ts: &Terms) -> bool {
    let all = 0..ts.final_lengths()[0] as u32;
    all.map(|k| ts.nth(k))
        .all(|t| ts.children(t).iter().all(|c| *c < t))
}

#[test]
fn it_is_what_add_would_have_made() {
    let (ts, mut it) = (Terms::new(), Draft::default());
    let old = ts.add(Tm::I0);
    let leaf = ts.draft(&mut it, Tm::I1);
    let (pair, x) = (con(&ts, &mut it, &[old, leaf]), ts.name("x"));
    let fields = ts.draft_fields(&mut it, &[(x, pair)]);
    let record = ts.draft(&mut it, Tm::Rec(fields));
    // (another node comes between the drafting and the writing)
    ts.add(Tm::Prf);
    let at = ts.write_draft(&mut it);
    assert_eq!(ts.children(at.tm(record)), [at.tm(pair)]);
    assert_eq!(ts.children(at.tm(pair)), [old, at.tm(leaf)]);
    assert_eq!((ts.get(at.tm(leaf)), at.tm(old)), (Tm::I1, old));
    assert!(names_older_nodes(&ts));
}

#[test]
fn its_handles_name_nothing_outside_it() {
    let (ts, mut it, mut other) = (Terms::new(), Draft::default(), Draft::default());
    let leaf = ts.draft(&mut it, Tm::I1);
    let run = ts.draft_args(&mut it, &[leaf]);
    assert!(refused(|| ts.add(Tm::InS(leaf))));
    assert!(refused(|| ts.add(Tm::Spec(run))));
    assert!(refused(|| ts.args(&[leaf])));
    assert!(refused(|| ts.get(leaf)));
    assert!(refused(|| ts.draft(&mut other, Tm::InS(leaf))));
    assert!(refused(|| ts.draft(&mut other, Tm::Spec(run))));
    ts.write_draft(&mut it);
    assert!(refused(|| ts.draft(&mut it, Tm::InS(leaf))));
    assert!(refused(|| ts.draft_args(&mut it, &[leaf])));
}

#[test]
