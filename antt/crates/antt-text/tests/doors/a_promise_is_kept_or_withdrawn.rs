// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A promise: definitions that stand by their statements while other threads check their bodies (`Globals::promise`).

use crate::common;
use crate::judged::{Decides, judged};

use antt_terms::globals::{Kept, PreparedItem, Promise, Statement};
use antt_terms::level::Level;
use antt_terms::store::Resource;
use antt_terms::syntax::{DataId, DefId, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn def(ts: &Terms, d: DefId) -> TmId {
    ts.add(Tm::Def(d, levels(ts, &[])))
}

struct Promised {
    holder: DefId,
    symbol: DefId,
    sealed: DefId,
}

/// `symbol υname`, `δname : ty` owing, `sealed name : ty [Υ υname ↦ δname]`.
fn promise(g: &mut Globals, name: &str, ty: TmId) -> (Promise, Promised) {
    let cost = &mut Default::default();
    g.begin_group();
    let top = g.terms().add(Tm::CofTop);
    let symbol = g.add_symbol(cost, &format!("υ{name}"), top).expect("υ");
    let holder = g.add_owing(cost, &format!("δ{name}"), &[], ty).expect("δ");
    let ts = g.terms();
    let seal = ts.add(Tm::SubTy(ty, ts.add(Tm::CofSym(symbol)), def(ts, holder)));
    let sealed = (g.add_sealed_definition(cost, name, &[], seal)).expect("sealed");
    let promised = Promised {
        holder,
        symbol,
        sealed,
    };
    (g.promise().expect("free names"), promised)
}

/// A session with `data Two = a | b` and `data Empty`.
fn session() -> (Globals, DataId, DataId) {
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let two = plain("Two", vec![constant("a"), constant("b")]);
    let two = g.add_data(&two).expect("Two");
    let empty = g.add_data(&plain("Empty", vec![])).expect("Empty");
    (g, two, empty)
}

fn kept(hand: &mut Globals, promise: Promise, ty: TmId, body: TmId) -> Kept {
    hand.begin(promise);
    (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
    hand.done().expect("nothing is owing")
}

#[test]
fn what_is_promised_is_seen_by_no_door_until_it_is_installed() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let use_f = def(g.terms(), f.sealed);
    let refused = g
        .add_definition("early", &[], ty, use_f)
        .expect_err("hidden");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert!(g.judge(&[], Statement::Holds { ty, tm: use_f }).is_err());
    assert!(g.lookup("f").is_none() && g.name_taken("f"));
    let mut hand = g.hand();
    let a = point(hand.terms(), two, 0, &[]);
    let k = kept(&mut hand, p, ty, a);
    drop(hand);
    k.install().expect("installed");
    assert!(
        g.trust_report().is_clean_under::<Decides>(),
        "{:?}",
        g.trust_report()
    );
    g.add_definition("late", &[], ty, use_f).expect("seen now");
    g.mentions_cover_traces().expect("whole");
}

#[test]
fn a_body_cannot_name_its_own_statement_by_any_road() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    for own in [f.holder, f.sealed] {
        let own = def(hand.terms(), own);
        assert!(hand.keep(&mut Default::default(), ty, Some(own)).is_err());
        assert!(hand.add_definition("helper", &[], ty, own).is_err());
    }
    let p = hand.done().expect_err("owing");
    drop(hand);
    drop(p);
    assert!(g.trust_report().is_clean_under::<Decides>() && g.lookup("f").is_none());
    assert!(g.def(f.symbol).is_none());
}

#[test]
fn an_earlier_promise_is_not_kept_by_a_seal_over_it() {
    let (mut g, two, _) = session();
    let (ty, cost) = (sort(g.terms(), two, &[], &[]), &mut Default::default());
    g.begin_group();
    let early = g.add_owing(cost, "x", &[], ty).expect("x");
    let symbol = g.add_symbol(cost, "υf", g.terms().add(Tm::CofTop));
    let holder = g.add_definition("f.@unfolding", &[], ty, def(g.terms(), early));
    let (ts, face) = (g.terms(), g.terms().add(Tm::CofSym(symbol.expect("υ"))));
    let seal = ts.add(Tm::SubTy(ty, face, def(ts, holder.expect("holder"))));
    let sealed = (g.add_sealed_definition(cost, "f", &[], seal)).expect("sealed");
    let p = g.promise().expect("free names");
    let mut hand = g.hand();
    hand.begin(p);
    let by_f = def(hand.terms(), sealed);
    let refused = hand.keep(cost, ty, Some(by_f)).expect_err("a circle");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    let a = point(hand.terms(), two, 0, &[]);
    hand.keep(cost, ty, Some(a)).expect("kept");
    let kept = hand.done().expect("nothing is owing");
    drop(hand);
    kept.install().expect("installed");
    assert!(g.trust_report().is_clean_under::<Decides>());
}

/// The kernel behind has taken its type, and holds it still.
#[test]
fn a_holder_whose_body_is_refused_is_named_by_nothing() {
    let (mut g, two, empty) = session();
    let (ty, id) = (sort(g.terms(), empty, &[], &[]), g.reserve(0));
    g.next_is(0, id);
    let a = point(g.terms(), two, 0, &[]);
    (g.add_definition("f.@unfolding", &[], ty, a)).expect_err("it is no element");
    let tm = def(g.terms(), DefId(id));
    let refused = g.add_definition("false", &[], ty, tm).expect_err("gone");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert!(g.judge(&[], Statement::Holds { ty, tm }).is_err());
}

#[test]
fn two_promises_that_cite_each_other_both_stay_out() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let ((p, f), (q, h)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let mut hand = g.hand();
    let (by_h, by_f) = (def(hand.terms(), h.sealed), def(hand.terms(), f.sealed));
    let (kp, kq) = (kept(&mut hand, p, ty, by_h), kept(&mut hand, q, ty, by_f));
    drop(hand);
    let p = kp.install().expect_err("h is provisional");
    let q = kq.install().expect_err("f is provisional");
    drop(p);
    drop(q);
    assert!(
        g.trust_report().is_clean_under::<Decides>()
            && g.lookup("f").is_none()
            && g.lookup("h").is_none()
    );
}

#[test]
fn what_stands_on_a_broken_promise_is_not_installed() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let ((p, f), (q, _)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let mut hand = g.hand();
    let by_f = def(hand.terms(), f.sealed);
    let kq = kept(&mut hand, q, ty, by_f);
    drop(hand);
    drop(p);
    let q = kq.install().expect_err("f is gone");
    drop(q);
    assert!(g.trust_report().is_clean_under::<Decides>());
}

#[test]
fn another_type_than_the_promised_one_is_refused_and_an_owing_body_stops() {
    let (mut g, two, empty) = session();
    let (of_two, of_empty) = (
        sort(g.terms(), two, &[], &[]),
        sort(g.terms(), empty, &[], &[]),
    );
    let ((p, _), (q, h)) = (promise(&mut g, "f", of_empty), promise(&mut g, "h", of_two));
    let mut hand = g.hand();
    hand.begin(p);
    let a = point(hand.terms(), two, 0, &[]);
    let other = hand.keep(&mut Default::default(), of_two, Some(a));
    assert_eq!(
        other.expect_err("another type").kind,
        ErrorKind::TypeMismatch
    );
    let (ty, b) = (of_two, def(hand.terms(), h.holder));
    let stopped = hand
        .judge(&[], Statement::Equal { ty, a, b })
        .expect_err("no answer");
    assert_eq!(stopped.limit, Some(Resource::Body));
    drop((hand, q));
}

#[test]
fn the_promised_type_is_wanted_as_it_was_written() {
    let (mut g, two, _) = session();
    let of_two = |g: &Globals| sort(g.terms(), two, &[], &[]);
    let universe = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    let other = (g.add_definition("Other", &[], universe, of_two(&g))).expect("Other");
    let ty = of_two(&g);
    let (p, _) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    let (a, by_name) = (point(hand.terms(), two, 0, &[]), def(hand.terms(), other));
    let refused = hand.keep(&mut Default::default(), by_name, Some(a));
    assert_eq!(
        refused.expect_err("another term").kind,
        ErrorKind::TypeMismatch
    );
    let again = of_two(&hand);
    (hand.keep(&mut Default::default(), again, Some(a))).expect("the same term");
}

#[test]
fn a_group_that_fails_takes_a_kept_body_back() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    hand.begin_group();
    let (a, use_f) = (
        point(hand.terms(), two, 0, &[]),
        def(hand.terms(), f.sealed),
    );
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    (hand.add_definition("after", &[], ty, use_f)).expect("f is seen now");
    hand.end_group(false);
    assert!(hand.add_definition("again", &[], ty, use_f).is_err());
    assert_eq!(hand.tail().len(), 0);
    assert!(hand.done().is_err());
}

#[test]
fn tokens_and_hands_are_not_to_be_mixed() {
    let panics = |f: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(f)).is_err();
    let ((mut g, two, _), (mut other, ..)) = (session(), session());
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, _) = promise(&mut g, "f", ty);
    let (mut p, mut foreign) = (Some(p), other.hand());
    assert!(panics(&mut || foreign.begin(p.take().unwrap())));
    let hand = g.hand();
    let a = point(hand.terms(), two, 0, &[]);
    let yes = hand
        .judge(&[], Statement::Holds { ty, tm: a })
        .unwrap()
