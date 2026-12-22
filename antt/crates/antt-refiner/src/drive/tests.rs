

















                el.m.meter.walk(1 << 10)
            assert!(made.rows.iter().all(|it| it.kernel == Kernel::Unadmitted));
            assert_eq!(made.stop.map(|no| no.at), Some(HERE));
            el.mark_lost(t);
            el.pass_over_all(t, since, rule());
            let before = el.read.mark();
            let made = w.run(&tree, &NoCalls).0;
            let since = if own { before } else { el.read.mark() };
            loop {
            Ok(())
            unreachable!("a function")
            whole(el)?;
            }
        assert_eq!(el.m.meter.spent(), spent);
        assert_eq!(refused(after(&w, &tree, forgets)).0, Kind::Internal);
        assert_eq!(refused(after(&w, &tree, whole)).1, HERE);
        assert_eq!(refused(el.ask_dropped()), (Kind::CannotInfer, HERE));
        assert_eq!(told, Err(Stopped::Limit(values::Limit::Steps)));
        bytes: w.mode.bytes,
        contents: None,
        data.add_tm(unread, HERE, Default::default());
        el.begin_group();
        el.body(cx, d, ty, "pred").map(drop)
        el.nothing_is_passed_over()
        el.owe_type(cx, universe, HERE);
        el.owe_type(cx, universe, HERE);
        floor: w.mode.floor,
        for tree in [tree, data] {
        let (cx, d) = (el.empty_cx(), el.tree.root());
        let (cx, universe) = (el.empty_cx(), el.mk(values::Node::Type(open)));
        let (cx, zero) = (el.empty_cx(), el.m.level_nat(0));
        let DeclKind::Function { ty, .. } = el.tree[d].kind else {
        let forgets = |el: &mut El| whole(el).map(|()| el.mark_lost(t));
        let mut data = w.data("One", &[("one", N("One"))]);
        let mut el = El::new(m, tree, w, &NoCalls, &w.mode, Default::default());
        let mut tree = pred(&w);
        let open = el.level_blank(HERE, antt_tree::finding::LevelOrigin::Written);
        let spent = el.m.meter.spent();
        let told = el.telling(|el| {
        let ty = el.eval(cx, ty);
        let ty = el.ty(cx, ty, false)?.0.tm;
        let universe = el.mk(values::Node::Type(zero));
        let w = with_nat();
        move |el: &mut El| {
        name: None,
        Ok(())
        Ok(())
        Ok(())
        steps: w.mode.steps,
        tree.add_tm(unread, HERE, Default::default());
        whole(el)?;
        whole(el)?;
        whole(el)?;
        work(&mut el).expect("it is right");
        }
        }
        });
        };
    (no.kind(), no.at)
    _ = after(&w, &pred(&w), asks);
    assert_eq!(after(&w, &pred(&w), endless), Ok(()));
    assert_eq!(after(&w, &pred(&w), whole), Ok(()));
    assert_eq!(after(&w, &tree, passes(true)), Ok(()));
    assert_eq!(refused(after(&w, &pred(&w), compiles)).0, Kind::Internal);
    assert_eq!(refused(after(&w, &pred(&w), owes)), (Kind::Internal, HERE));
    assert_eq!(refused(after(&w, &pred(&w), withdraws)).0, Kind::Internal);
    assert_eq!(refused(after(&w, &tree, passes(false))).0, Kind::Internal);
    el.declaration(&mut Made::default())
    for t in (0..tree.tms()).map(TmId::new).filter(names) {
    for unread in [Text::Refused(0), hole] {
    let (t, rule) = (t.expect("a variable"), || crate::text::Rule::NeedsACall);
    let asks = |el: &mut El| {
    let clauses: [(&[T], T); 2] = [(&[N("zero")], N("zero")), (&[app("suc", [N("n")])], N("n"))];
    let compiles = |el: &mut El| {
    let endless = |el: &mut El| {
    let hole = Text::Hole {
    let limits = Limits {
    let made = w.run(&nat, &NoCalls).0;
    let mut t = (0..tree.tms()).map(TmId::new);
    let mut w = World::new();
    let names = |t: &TmId| matches!(tree[*t], Text::Var(_) | Text::Pi(..));
    let nat = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let no = found.expect_err("a guard refuses");
    let owes = |el: &mut El| {
    let passes = |own: bool| {
    let t = t.rfind(|&t| matches!(tree[t], Text::Var(_)));
    let tree = pred(&w);
    let tree = pred(&w);
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let w = with_nat();
    let withdraws = |el: &mut El| whole(el).map(|()| el.items.mentioned = 0);
    pi([("", N("Nat"))], N("Nat"))
    values::Worker::new(&w.session).task(&Items(w), limits, |m| {
    w
    w.function("pred", &on_nat(), &clauses)
    w.keep(&["Nat", "zero", "suc"], made);
    }
    }
    })
    };
    };
    };
    };
    };
    };
    };
#[allow(dead_code)]
#[path = "../../tests/common/mod.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The last guards of a run: a rule that forgets a check is caught before the group is admitted.
/// What the guards say after `work`.
fn a_clause_that_was_not_checked_is_refused() {
fn a_name_that_no_part_holds_is_refused() {
fn a_reading_that_was_lost_stays_lost_when_another_is_passed_over() {
fn a_term_whose_rule_has_not_ended_is_refused() {
fn a_whole_run_passes() {
fn after(w: &World, tree: &Tree, work: impl FnOnce(&mut El) -> Res) -> Res {
fn dropped_text_that_cannot_be_asked_about_is_refused() {
fn dropped_text_that_was_not_asked_about_is_refused() {
fn on_nat() -> T {
fn pred(w: &World) -> Tree {
fn refused(found: Res) -> (Kind, Place) {
fn telling_that_does_not_end_is_stopped() {
fn text_that_no_rule_has_read_is_refused() {
fn whole(el: &mut El) -> Res {
fn with_nat() -> World {
mod common;
use antt_tree::syntax::{Tm as Text, TmId};
use common::T::{self, N};
use common::{HERE, World, app, pi};
use crate::solver::NoCalls;
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
