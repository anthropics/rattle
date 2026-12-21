// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An id that `Globals::reserve` gave names one item at most, and that item cannot name itself (`docs/kernel/interface.md`, "Reserved ids").

use crate::common;
use crate::judged::judged;

use antt_terms::globals::PreparedItem;
use antt_terms::level::Level;
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn session() -> (Globals, TmId, TmId) {
    let g = judged(Globals::on(StackBudget::UNLIMITED));
    let [ty, body] = [1, 0].map(|n| universe(g.terms(), Level::constant(n)));
    (g, ty, body)
}

fn panics(misuse: impl FnOnce()) -> bool {
    catch_unwind(AssertUnwindSafe(misuse)).is_err()
}

#[test]
fn an_item_gets_the_id_that_was_reserved_for_it() {
    let (mut g, ty, body) = session();
    let [first, second] = [g.reserve(0), g.reserve(0)];
    g.next_is(0, second);
    let third = g.reserve(0);
    assert!(first < second && second < third);
    assert_eq!(
        g.add_definition("a", &[], ty, body).ok(),
        Some(DefId(second))
    );
    g.next_is(0, first);
    assert_eq!(
        g.add_definition("b", &[], ty, body).ok(),
        Some(DefId(first))
    );
    assert_eq!(
        g.add_definition("c", &[], ty, body).ok(),
        Some(DefId(third + 1))
    );
}

#[test]
fn an_id_that_was_not_reserved_is_not_taken() {
    let (mut g, ty, body) = session();
    let held = g.add_definition("a", &[], ty, body).expect("admitted").0;
    assert!(g.add_definition("refused", &[], body, ty).is_err());
    for id in [held, held + 1, held + 2] {
        assert!(panics(|| g.next_is(0, id)), "{id}");
    }
    let of_a_record = g.reserve(2);
    assert!(panics(|| g.next_is(1, of_a_record)));
}
