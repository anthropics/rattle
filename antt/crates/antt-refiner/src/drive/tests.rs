// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last guards of a run: a rule that forgets a check is caught before the group is admitted.

#[allow(dead_code)]
#[path = "../../tests/common/mod.rs"]
mod common;

use super::*;
use crate::solver::NoCalls;
use antt_tree::syntax::{Tm as Text, TmId};
use common::T::{self, N};
use common::{HERE, World, app, pi};

fn with_nat() -> World {
    let mut w = World::new();
    let nat = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let made = w.run(&nat, &NoCalls).0;
    w.keep(&["Nat", "zero", "suc"], made);
    w
}

fn on_nat() -> T {
    pi([("", N("Nat"))], N("Nat"))
}

fn pred(w: &World) -> Tree {
    let clauses: [(&[T], T); 2] = [(&[N("zero")], N("zero")), (&[app("suc", [N("n")])], N("n"))];
    w.function("pred", &on_nat(), &clauses)
}

/// What the guards say after `work`.
fn after(w: &World, tree: &Tree, work: impl FnOnce(&mut El) -> Res) -> Res {
    let limits = Limits {
        steps: w.mode.steps,
        bytes: w.mode.bytes,
        floor: w.mode.floor,
    };
    values::Worker::new(&w.session).task(&Items(w), limits, |m| {
        let mut el = El::new(m, tree, w, &NoCalls, &w.mode, Default::default());
        el.begin_group();
        work(&mut el).expect("it is right");
        el.nothing_is_passed_over()
    })
}

fn whole(el: &mut El) -> Res {
    el.declaration(&mut Made::default())
}

fn refused(found: Res) -> (Kind, Place) {
    let no = found.expect_err("a guard refuses");
    (no.kind(), no.at)
}

#[test]
fn a_whole_run_passes() {
    let w = with_nat();
    assert_eq!(after(&w, &pred(&w), whole), Ok(()));
}

#[test]
fn dropped_text_that_was_not_asked_about_is_refused() {
    let w = with_nat();
    let owes = |el: &mut El| {
        whole(el)?;
        let (cx, zero) = (el.empty_cx(), el.m.level_nat(0));
        let universe = el.mk(values::Node::Type(zero));
        el.owe_type(cx, universe, HERE);
        Ok(())
    };
    assert_eq!(refused(after(&w, &pred(&w), owes)), (Kind::Internal, HERE));
}

#[test]
fn dropped_text_that_cannot_be_asked_about_is_refused() {
    let w = with_nat();
    let asks = |el: &mut El| {
        whole(el)?;
        let open = el.level_blank(HERE, antt_tree::finding::LevelOrigin::Written);
        let (cx, universe) = (el.empty_cx(), el.mk(values::Node::Type(open)));
        el.owe_type(cx, universe, HERE);
        assert_eq!(refused(el.ask_dropped()), (Kind::CannotInfer, HERE));
        Ok(())
    };
    _ = after(&w, &pred(&w), asks);
}

#[test]
fn a_clause_that_was_not_checked_is_refused() {
