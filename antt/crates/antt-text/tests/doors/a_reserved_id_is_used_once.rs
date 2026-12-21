












        assert!(panics(|| g.next_is(0, id)), "{id}");
        g.add_definition("a", &[], ty, body).ok(),
        g.add_definition("b", &[], ty, body).ok(),
        g.add_definition("c", &[], ty, body).ok(),
        g.begin_checking(&[&earlier, &between, &later])
        Some(DefId(first))
        Some(DefId(second))
        Some(DefId(third + 1))
    (g, ty, body)
    )));
    );
    );
    );
    assert!(first < second && second < third);
    assert!(g.add_definition("circle", &[], ty, itself).is_err());
    assert!(g.add_definition("refused", &[], body, ty).is_err());
    assert!(g.add_definition("refused", &[], body, ty).is_err());
    assert!(panics(|| drop(
    assert!(panics(|| drop(g.begin_checking(&[&circle]))));
    assert!(panics(|| drop(g.begin_checking(&[&record]))));
    assert!(panics(|| g.next_is(0, id)));
    assert!(panics(|| g.next_is(0, id)));
    assert!(panics(|| g.next_is(0, prepared)));
    assert!(panics(|| g.next_is(1, of_a_record)));
    assert!(panics(|| hand.next_is(0, prepared)));
    assert!(panics(|| hand.next_is(0, reserved)));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    catch_unwind(AssertUnwindSafe(misuse)).is_err()
    for id in [held, held + 1, held + 2] {
    g.next_is(0, first);
    g.next_is(0, id);
    g.next_is(0, id);
    g.next_is(0, id);
    g.next_is(0, second);
    g.next_is(1, low);
    g.next_is(2, g.reserve(2));
    let (hand, reserved) = (g.hand(), g.reserve(0));
    let (mut g, ..) = session();
    let (mut g, ty, _) = session();
    let (mut g, ty, _) = session();
    let (mut g, ty, body) = session();
    let (mut g, ty, body) = session();
    let (mut g, ty, body) = session();
    let (mut g, ty, body) = session();
    let (mut g, ty, body) = session();
    let [first, second] = [g.reserve(0), g.reserve(0)];
    let [ty, body] = [1, 0].map(|n| universe(g.terms(), Level::constant(n)));
    let between = PreparedItem::Def(g.prepare_definition("b", &[], ty, body));
    let circle = PreparedItem::Def(g.prepare_definition("circle", &[], ty, itself));
    let earlier = PreparedItem::Data(g.prepare_data(plain("A", vec![])));
    let g = judged(Globals::on(StackBudget::UNLIMITED));
    let held = g.add_definition("a", &[], ty, body).expect("admitted").0;
    let id = g.reserve(0);
    let id = g.reserve(0);
    let id = g.reserve(0);
    let itself = g.terms().add(Tm::Def(DefId(id), levels(g.terms(), &[])));
    let itself = g.terms().add(Tm::Def(DefId(id), levels(g.terms(), &[])));
    let later = PreparedItem::Data(g.prepare_data(plain("C", vec![])));
    let low = g.reserve(1);
    let of_a_record = g.reserve(2);
    let prepared = g.prepare_definition("a", &[], ty, body).id().0;
    let record = PreparedItem::Record(g.prepare_record(&empty_record("R")));
    let third = g.reserve(0);
    }
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An id that `Globals::reserve` gave names one item at most, and that item cannot name itself (`docs/kernel/interface.md`, "Reserved ids").
fn a_definition_does_not_name_its_own_reserved_id() {
fn a_load_takes_no_item_that_an_earlier_one_could_name() {
fn a_load_takes_no_item_whose_id_was_reserved() {
fn a_prepared_id_and_another_hands_are_not_taken() {
fn an_id_that_was_not_reserved_is_not_taken() {
fn an_item_gets_the_id_that_was_reserved_for_it() {
fn panics(misuse: impl FnOnce()) -> bool {
fn session() -> (Globals, TmId, TmId) {
fn the_id_of_a_refused_item_is_not_taken_again() {
use antt_terms::globals::PreparedItem;
use antt_terms::level::Level;
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use common::*;
use crate::common;
use crate::judged::judged;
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
