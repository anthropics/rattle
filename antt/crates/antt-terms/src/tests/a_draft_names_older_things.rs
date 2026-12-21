










        (before, before)
        (ts.final_lengths(), first.final_lengths()),
        .all(|t| ts.children(t).iter().all(|c| *c < t))
        last = ts.draft(&mut it, Tm::InS(last));
    );
    // (another node comes between the drafting and the writing)
    all.map(|k| ts.nth(k))
    assert!(names_older_nodes(&ts));
    assert!(names_older_nodes(&ts));
    assert!(names_older_nodes(&ts));
    assert!(refused(|| another.draft(&mut it, Tm::I0)));
    assert!(refused(|| another.write_draft(&mut it)));
    assert!(refused(|| Terms::over(ts.shared()).draft(&mut it, Tm::I0)));
    assert!(refused(|| ts.add(Tm::InS(elsewhere.tm(all[2])))));
    assert!(refused(|| ts.add(Tm::InS(leaf))));
    assert!(refused(|| ts.add(Tm::InS(leaf))));
    assert!(refused(|| ts.add(Tm::Spec(elsewhere.args(run)))));
    assert!(refused(|| ts.add(Tm::Spec(run))));
    assert!(refused(|| ts.args(&[leaf])));
    assert!(refused(|| ts.draft(&mut it, Tm::InS(first_of_them))));
    assert!(refused(|| ts.draft(&mut it, Tm::InS(leaf))));
    assert!(refused(|| ts.draft(&mut it, Tm::InS(scratch))));
    assert!(refused(|| ts.draft(&mut it, Tm::InS(scratch))));
    assert!(refused(|| ts.draft(&mut other, Tm::InS(leaf))));
    assert!(refused(|| ts.draft(&mut other, Tm::Spec(run))));
    assert!(refused(|| ts.draft_args(&mut it, &[leaf])));
    assert!(refused(|| ts.get(leaf)));
    assert!(refused(|| ts.write_draft(&mut it)));
    assert!(refused(|| ts.write_draft(&mut it)));
    assert_eq!(
    assert_eq!((ts.get(at.tm(leaf)), at.tm(old)), (Tm::I1, old));
    assert_eq!(first.get(at.tm(leaf)), Tm::I0);
    assert_eq!(ts.children(at.tm(pair)), [old, at.tm(leaf)]);
    assert_eq!(ts.children(at.tm(record)), [at.tm(pair)]);
    assert_eq!(ts.get(elsewhere.tm(all[0])), Tm::I0);
    catch_unwind(AssertUnwindSafe(work)).is_err()
    drop(region);
    drop(region);
    for _ in 0..1 << 16 {
    last = con(&ts, &mut it, &[last]);
    let (before, mut last) = (ts.final_lengths(), ts.draft(&mut it, Tm::I1));
    let (data, args) = (DataId(0), ts.draft_args(to, args));
    let (pair, x) = (con(&ts, &mut it, &[old, leaf]), ts.name("x"));
    let (scratch, leaf) = (ts.add(Tm::I0), ts.draft(&mut it, Tm::I1));
    let (ts, another, mut it) = (Terms::new(), Terms::new(), Draft::default());
    let (ts, mut it) = (first.hand(), Draft::default());
    let (ts, mut it) = (Terms::new(), Draft::default());
    let (ts, mut it) = (Terms::new(), Draft::default());
    let (ts, mut it, mut other) = (Terms::new(), Draft::default(), Draft::default());
    let (ts, mut it, mut other) = (Terms::new(), Draft::default(), Draft::default());
    let all = 0..ts.final_lengths()[0] as u32;
    let all = [Tm::I0, Tm::I1, Tm::Prf].map(|t| ts.draft(&mut it, t));
    let at = ts.write_draft(&mut it);
    let at = ts.write_draft(&mut it);
    let elsewhere = ts.write_draft(&mut other);
    let fields = ts.draft_fields(&mut it, &[(x, pair)]);
    let first_of_them = last;
    let leaf = ts.draft(&mut it, Tm::I0);
    let leaf = ts.draft(&mut it, Tm::I1);
    let leaf = ts.draft(&mut it, Tm::I1);
    let mut first = Terms::with_capacity(ArenaCapacity::with_nodes(0)).expect("room");
    let old = ts.add(Tm::I0);
    let record = ts.draft(&mut it, Tm::Rec(fields));
    let region = ts.scratch();
    let region = ts.scratch();
    let run = ts.draft_args(&mut it, &[leaf]);
    let run = ts.draft_args(&mut it, &all);
    ts.add(Tm::Prf);
    ts.draft(&mut it, Tm::I1);
    ts.draft(&mut other, Tm::I0);
    ts.draft(to, Tm::Con(ConRef { data, con: 0 }, args))
    ts.write_draft(&mut it);
    ts.write_draft(&mut it);
    }
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a caller of `Terms::draft` and `Terms::write_draft` cannot do to the arena.
fn a_full_arena_takes_none_of_it() {
fn con(ts: &Terms, to: &mut Draft, args: &[TmId]) -> TmId {
fn it_belongs_to_one_arena_and_to_no_task_or_open_region() {
fn it_is_what_add_would_have_made() {
fn its_handles_are_not_a_regions() {
fn its_handles_name_nothing_outside_it() {
fn names_older_nodes(ts: &Terms) -> bool {
fn refused<T>(work: impl FnOnce() -> T) -> bool {
fn where_another_draft_was_written_gives_older_things_or_nothing() {
use crate::syntax::{ArenaCapacity, ConRef, DataId, Draft, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};
}
}
}
}
}
}
}
}
}
