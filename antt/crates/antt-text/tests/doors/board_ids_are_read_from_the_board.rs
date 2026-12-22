









            assert_eq!(g.finish_checking(load), 3);
            drop(load);
            g.abandon_prepared();
            prepare(&mut g, "B"),
            PreparedItem::Data(g.prepare_data(nat_sig())),
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
        ];
        assert_eq!(seen(&g), 0);
        assert_eq!(seen(&g), if finish { 3 } else { 0 });
        clippy::mem_forget,
        fields: vec![],
        if finish {
        items.into_iter().for_each(|item| check(&load, item));
        let ids: Vec<ItemRef> = items.iter().map(PreparedItem::item).collect();
        let items = [
        let load = g.begin_checking(&items.iter().collect::<Vec<_>>());
        let seen = |g: &Globals| ids.iter().filter_map(|it| g.items().name_of(*it)).count();
        level: Level::constant(0),
        level_names: vec![],
        name: name.into(),
        params: vec![],
        reason = "the test asks what the kernel does after a leak"
        }
        } else {
    #[expect(
    (load.worker(StackBudget::UNLIMITED).check(item).verdict).expect("well typed");
    )]
    assert!(!g.load_in_flight());
    assert!(!g.load_in_flight());
    assert!(!g.load_in_flight());
    assert!(g.load_in_flight());
    assert!(g.load_in_flight());
    assert!(g.load_in_flight());
    assert_eq!(g.finish_checking(load), 0);
    define(&mut g, "after");
    drop(dropped);
    for finish in [false, true] {
    g.add_definition(name, &[], t, b).expect("admitted")
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
    let (t, b) = (ty(g, 1), ty(g, 0));
    let (t, b) = (ty(g, 1), ty(g, 0));
    let _ = g.begin_checking(&[]);
    let _ = g.carrying(Box::new(()));
    let _load = g.begin_checking(&[]);
    let _load = g.begin_checking(&[]);
    let dropped = g.begin_checking(&[]);
    let load = g.begin_checking(&[]);
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    PreparedItem::Def(g.prepare_definition(name, &[], t, b))
    RecordSig {
    std::mem::forget(g.begin_checking(&[]));
    }
    }
#[should_panic(expected = "a load of this session is already being checked")]
#[should_panic(expected = "nothing can be installed while a load of this session is being checked")]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A load's items are seen by nobody else until they are installed; nothing is installed, and no second load begun, while a
//! load is in flight.
/// (a driver that unwound), after which the session's doors work again; a `Checking` that is
/// `foreign_prepared.rs`.)
/// A load is in flight from `begin_checking` to `finish_checking`, or to the drop of its `Checking`
/// A load's rows are its own until they are installed, and nobody's if it is dropped.
/// forgotten keeps it in flight. (This held before the count was one of its own, too: no test
/// outside globals.rs can tell the two counts apart.)
/// What wants the tables to itself does not get them while a load is in flight. (The one-shot doors refuse at their entry:
fn a_load_is_in_flight_while_its_checking_lives() {
fn a_second_load_is_not_begun_while_one_is_in_flight() {
fn check(load: &antt_terms::globals::Checking, item: PreparedItem) {
fn define(g: &mut Globals, name: &str) -> DefId {
fn empty_record(name: &str) -> RecordSig {
fn nothing_is_installed_while_a_load_is_in_flight() {
fn prepare(g: &mut Globals, name: &str) -> PreparedItem {
fn ty(g: &Globals, l: u32) -> TmId {
fn what_a_load_has_checked_is_seen_once_it_is_installed() {
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::stack::StackBudget;
use crate::build::*;
use crate::data::nat_sig;
}
}
}
}
}
}
}
}
}
