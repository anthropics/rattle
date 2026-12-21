// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hand whose items never settle (`Globals::hand_apart`).

use crate::common;
use crate::judged::judged;

use antt_terms::syntax::{ConRef, Tm};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn its_items_and_names_are_its_own() {
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let two = two(&mut g);
    let (mut one, mut other) = (g.hand_apart(), g.hand_apart());
    let made = [&mut one, &mut other].map(|hand| {
        let ty = sort(hand.terms(), two, &[], &[]);
        let a = point(hand.terms(), two, 0, &[]);
        let f = hand.add_definition("f", &[], ty, a).expect("f");
        let [x, y] = ["X", "Y"].map(|it| hand.add_data(&plain(it, vec![constant("c")])));
        assert!(hand.tail().is_empty() && hand.add_definition("f", &[], ty, a).is_err());
        hand.begin_group();
        hand.add_data(&plain("Z", vec![constant("c")])).expect("Z");
        hand.end_group(false);
        let [x, y] = [x, y].map(|it| ConRef {
            data: it.expect("a free name"),
            con: 0,
        });
        assert_eq!(hand.cons_named("c"), [x, y]);
        assert!(hand.items().con_name_shared(x) && !hand.name_taken("Z"));
        (ty, f)
    });
    assert_eq!(
        [&one, &other].map(|it| it.lookup("f")),
        made.map(|it| Some(it.1))
    );
