// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load's items are seen by nobody else until they are installed; nothing is installed, and no second load begun, while a
//! load is in flight.
use crate::build::*;
use crate::data::nat_sig;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::stack::StackBudget;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

fn define(g: &mut Globals, name: &str) -> DefId {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.add_definition(name, &[], t, b).expect("admitted")
}

fn prepare(g: &mut Globals, name: &str) -> PreparedItem {
    let (t, b) = (ty(g, 1), ty(g, 0));
    PreparedItem::Def(g.prepare_definition(name, &[], t, b))
}

fn empty_record(name: &str) -> RecordSig {
    RecordSig {
        name: name.into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

fn check(load: &antt_terms::globals::Checking, item: PreparedItem) {
    (load.worker(StackBudget::UNLIMITED).check(item).verdict).expect("well typed");
}

/// A load's rows are its own until they are installed, and nobody's if it is dropped.
#[test]
fn what_a_load_has_checked_is_seen_once_it_is_installed() {
    let mut g = globals();
    for finish in [false, true] {
        let items = [
            prepare(&mut g, "B"),
            PreparedItem::Data(g.prepare_data(nat_sig())),
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
        ];
        let ids: Vec<ItemRef> = items.iter().map(PreparedItem::item).collect();
        let load = g.begin_checking(&items.iter().collect::<Vec<_>>());
        items.into_iter().for_each(|item| check(&load, item));
        let seen = |g: &Globals| ids.iter().filter_map(|it| g.items().name_of(*it)).count();
