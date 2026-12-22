




            .add_definition("g", &[], ty, named)
            .expect("f");
            .expect_err("hidden");
            con: 0,
            data: it.expect("a free name"),
        (ty, f)
        [&one, &other].map(|it| it.lookup("f")),
        assert!(hand.items().con_name_shared(x) && !hand.name_taken("Z"));
        assert!(hand.tail().is_empty() && hand.add_definition("f", &[], ty, a).is_err());
        assert_eq!(hand.cons_named("c"), [x, y]);
        assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
        g.add_owing(&mut Default::default(), "f", &[], ty)
        g.begin_group();
        g.promise()
        hand.add_data(&plain("Z", vec![constant("c")])).expect("Z");
        hand.begin_group();
        hand.end_group(false);
        let [x, y] = ["X", "Y"].map(|it| hand.add_data(&plain(it, vec![constant("c")])));
        let [x, y] = [x, y].map(|it| ConRef {
        let a = point(hand.terms(), two, 0, &[]);
        let f = hand.add_definition("f", &[], ty, a).expect("f");
        let named = reader.terms().add(Tm::Def(f, levels(reader.terms(), &[])));
        let refused = reader
        let ty = sort(hand.terms(), two, &[], &[]);
        made.map(|it| Some(it.1))
        });
    (g.add_data(&plain("S", vec![constant("c")]))).expect("free");
    );
    assert!(!["f", "X", "c"].iter().any(|it| g.name_taken(it)));
    assert!(!g.name_taken("h"));
    assert!(catch_unwind(AssertUnwindSafe(|| hand.begin(promise))).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| hand.done())).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| hand.promise())).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| owes(&mut hand))).is_err());
    assert_eq!(
    assert_eq!(one.cons_named("c").len(), 3);
    assert_eq!(one.lookup("later"), Some(later));
    for reader in [&mut g, &mut other, &mut below] {
    hand.add_definition("h", &[], ty, a).expect("a free name");
    let (mut one, mut other) = (g.hand_apart(), g.hand_apart());
    let (ty, f) = made[0];
    let a = point(g.terms(), two, 0, &[]);
    let a = point(hand.terms(), two, 0, &[]);
    let later = g.add_definition("later", &[], ty, a).expect("free");
    let made = [&mut one, &mut other].map(|hand| {
    let mut below = one.hand();
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let mut hand = g.hand_apart();
    let mut hand = g.hand_apart();
    let owes = |g: &mut Globals| {
    let promise = owes(&mut g).expect("a free name");
    let two = two(&mut g);
    let two = two(&mut g);
    let ty = sort(g.terms(), two, &[], &[]);
    }
    });
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A hand whose items never settle (`Globals::hand_apart`).
fn it_promises_nothing() {
fn its_items_and_names_are_its_own() {
use antt_terms::syntax::{ConRef, Tm};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use crate::common;
use crate::judged::judged;
use std::panic::{AssertUnwindSafe, catch_unwind};
}
}
