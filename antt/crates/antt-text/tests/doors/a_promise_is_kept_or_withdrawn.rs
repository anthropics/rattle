


























                    .expect("settled");
                    kept.recv().unwrap().install().expect("in file order");
                (walker.add_definition(&format!("M{module}.g{k}"), &[], ty, use_f))
                .add_definition(&format!("f{k}.h"), &[], big, small)
                .add_definition(&format!("{name}.h"), &[], big, small)
                .expect("helper");
                .expect("helper");
                assert_eq!(walker.add_data(&data).expect("data"), id);
                for kept in waiting.drain(..) {
                let data = plain(&format!("M{module}.D{k}"), vec![]);
                let id = walker.next_data_id();
                let use_f = def(walker.terms(), f.sealed);
                universe(ts, Level::constant(level + 1)),
                universe(ts, Level::constant(level + 1)),
                universe(ts, Level::constant(level)),
                universe(ts, Level::constant(level)),
                }
            && g.lookup("f").is_none()
            && g.lookup("h").is_none()
            (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
            (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
            );
            );
            .collect()
            .collect();
            .flat_map(|r| r.join().unwrap())
            .into_iter()
            .into_iter()
            .map(|hand| s.spawn(|| work(hand)))
            back.send(hand.done().expect("done")).unwrap();
            before = Some(f.sealed);
            hand.begin(p);
            hand.begin(p);
            if k % 50 == 49 {
            let (back, kept) = std::sync::mpsc::channel();
            let (big, small) = (
            let (big, small) = (
            let (level, x) = (k as u32 % 7 + 10, ts.name(&format!("x{}", k % 50)));
            let (level, x) = (name.len() as u32 + 10, ts.name(&format!("x{name}")));
            let (name, p, before, back): Job = job;
            let (p, f) = promise(&mut walker, &name, ty);
            let before = k.checked_sub(1).map(|j: usize| def(ts, ids[j].sealed));
            let body = ts.add(Tm::Let(x, big, def(ts, helper), value));
            let body = ts.add(Tm::Let(x, big, def(ts, helper), value));
            let helper = hand
            let helper = hand
            let name = format!("M{module}.f{k}");
            let send = send.clone();
            let ts = hand.terms();
            let ts = hand.terms();
            let ts = hand.terms();
            let ts = hand.terms();
            let value = before.map_or_else(|| point(ts, two, 0, &[]), |d| def(ts, d));
            let value = before.unwrap_or_else(|| point(ts, two, 0, &[]));
            made.push((k, hand.done().expect("done")));
            s.spawn(move || walk(walker, module, send));
            s.spawn(|| work(hand));
            send.send((name, p, before, back)).unwrap();
            waiting.push_back(kept);
            }
        "a second body"
        "{:?}",
        ("begin_checking", |h| _ = h.begin_checking(&[])),
        ("prepare_data", |h| _ = h.add_data(&plain("X", vec![]))),
        ("prepare_record", |h| _ = h.add_record(&empty_record("X"))),
        (0..2).map(|_| g.hand()).collect(),
        (0..6).map(|_| g.hand()).collect(),
        .add_definition("early", &[], ty, use_f)
        .expect("the session goes on");
        .expect_err("hidden");
        .expect_err("no answer");
        .judge(&[], Statement::Equal { ty, a, b })
        .judge(&[], Statement::Holds { ty, tm: a })
        .map(|k| promise(&mut g, &format!("f{k}"), ty))
        .unwrap()
        .unwrap();
        .unzip();
        assert!(!g.name_taken("X"), "{door}");
        assert!(hand.add_definition("helper", &[], ty, own).is_err());
        assert!(hand.add_definition("where.0", &[], ty, a).is_err());
        assert!(hand.keep(&mut Default::default(), ty, Some(own)).is_err());
        assert!(why.contains(door) && why.contains("has taken a promise up"));
        assert_eq!(hand.lookup("where.0"), Some(d));
        def(hand.terms(), f.sealed),
        drop(send);
        ErrorKind::TypeMismatch
        ErrorKind::TypeMismatch
        for (module, walker) in walkers.into_iter().enumerate() {
        for hand in hands {
        for k in 0..1500 {
        g.trust_report()
        g.trust_report().is_clean_under::<Decides>()
        g.trust_report().is_clean_under::<Decides>(),
        hand.begin(p);
        hand.begin_group();
        holder,
        kept(&mut hand, p, ty, b).install().is_err(),
        kept.install().expect("in file order");
        let (mut before, mut waiting) = (None, std::collections::VecDeque::new());
        let (mut g, two, _) = session();
        let (p, _) = promise(&mut g, "f", ty);
        let d = hand.add_definition("where.0", &[], ty, a).expect("its own");
        let mut hand = g.hand();
        let mut made = Vec::new();
        let next = || queue.lock().unwrap().next();
        let next = || queue.lock().unwrap().recv();
        let own = def(hand.terms(), own);
        let running: Vec<_> = hands
        let ty = sort(g.terms(), two, &[], &[]);
        let why = catch_unwind(AssertUnwindSafe(|| call(&mut hand))).expect_err(door);
        let why = why.downcast_ref::<String>().expect("words");
        made
        Option<DefId>,
        other.expect_err("another type").kind,
        point(g.terms(), two, 0, &[]),
        point(g.terms(), two, 0, &[]),
        point(hand.terms(), two, 0, &[]),
        point(hand.terms(), two, 0, &[]),
        point(hand.terms(), two, 1, &[]),
        Promise,
        refused.expect_err("another term").kind,
        running
        sealed,
        sort(g.terms(), empty, &[], &[]),
        sort(g.terms(), two, &[], &[]),
        sort(g.terms(), two, &[], &[]),
        sort(g.terms(), two, &[], &[]),
        std::sync::mpsc::Sender<Kept>,
        String,
        symbol,
        while let Ok(job) = next() {
        while let Some((k, p)) = next() {
        }
        }
        }
        }
        }
    (g, two, empty)
    (g.add_definition("f.@unfolding", &[], ty, a)).expect_err("it is no element");
    (g.add_owing(&mut Default::default(), "δ", &[], ty)).expect("δ");
    (g.promise().expect("free names"), promised)
    (hand.add_definition("after", &[], ty, use_f)).expect("f is seen now");
    (hand.keep(&mut Default::default(), again, Some(a))).expect("the same term");
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    (hand.keep(&mut Default::default(), ty, Some(b))).expect("kept again");
    (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    ];
    assert!(
    assert!(
    assert!(
    assert!(!g.end_group(false) && g.end_group(true));
    assert!(!yes.is_of(&g));
    assert!(!yes.is_of(&hand));
    assert!(catch_unwind(AssertUnwindSafe(|| g.end_group(true))).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| g.promise())).is_err());
    assert!(g.def(f.holder).is_none());
    assert!(g.def(f.symbol).is_none());
    assert!(g.defs().get(1 << 32).is_none());
    assert!(g.judge(&[], Statement::Holds { ty, tm }).is_err());
    assert!(g.judge(&[], Statement::Holds { ty, tm: use_f }).is_err());
    assert!(g.lookup("f").is_none() && g.name_taken("f"));
    assert!(g.lookup("where.0").is_none() && !g.name_taken("where.0"));
    assert!(g.trust_report().is_clean_under::<Decides>() && !g.name_taken("δ"));
    assert!(g.trust_report().is_clean_under::<Decides>() && g.lookup("f").is_none());
    assert!(g.trust_report().is_clean_under::<Decides>() && g.lookup("M1.g1499").is_some());
    assert!(g.trust_report().is_clean_under::<Decides>());
    assert!(g.trust_report().is_clean_under::<Decides>());
    assert!(g.trust_report().is_clean_under::<Decides>());
    assert!(hand.add_definition("again", &[], ty, use_f).is_err());
    assert!(hand.done().expect("nothing is owing").install().is_err());
    assert!(hand.done().is_err());
    assert!(one.end_group(true) && !other.end_group(true));
    assert!(panics(&mut || foreign.begin(p.take().unwrap())));
    assert_eq!(
    assert_eq!(
    assert_eq!(g.finish_checking(checking), 0);
    assert_eq!(g.lookup("outer"), Some(outer));
    assert_eq!(g.lookup("x"), Some(first));
    assert_eq!(g.trust_report().assumed.len(), 1);
    assert_eq!(hand.tail().len(), 0);
    assert_eq!(other.lookup("where.0"), g.lookup("where.0"));
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert_eq!(stopped.limit, Some(Resource::Body));
    checked.verdict.expect("the name is free");
    drop((hand, q));
    drop(hand);
    drop(hand);
    drop(hand);
    drop(hand);
    drop(hand);
    drop(p);
    drop(p);
    drop(p);
    drop(q);
    drop(q);
    for (_, kept) in made {
    for (door, call) in doors {
    for hand in [&mut one, &mut other] {
    for own in [f.holder, f.sealed] {
    g.add_definition("end", &[], ty, last)
    g.add_definition("late", &[], ty, use_f).expect("seen now");
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.begin_group();
    g.mentions_cover_traces().expect("whole");
    g.mentions_cover_traces().expect("whole");
    g.mentions_cover_traces().expect("whole");
    g.next_is(0, id);
    hand.begin(p);
    hand.begin(p);
    hand.begin(p);
    hand.begin(p);
    hand.begin(p);
    hand.begin(p);
    hand.begin(p);
    hand.begin(promise);
    hand.begin_group();
    hand.begin_group();
    hand.done().expect("nothing is owing")
    hand.end_group(false);
    hand.end_group(false);
    hand.keep(cost, ty, Some(a)).expect("kept");
    holder: DefId,
    k.install().expect("installed");
    kept.install().expect("installed");
    let ((mut g, two, _), (mut other, ..)) = (session(), session());
    let ((p, _), (q, h)) = (promise(&mut g, "f", of_empty), promise(&mut g, "h", of_two));
    let ((p, f), (q, _)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let ((p, f), (q, h)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let (a, b) = (
    let (a, by_name) = (point(hand.terms(), two, 0, &[]), def(hand.terms(), other));
    let (a, use_f) = (
    let (by_h, by_f) = (def(hand.terms(), h.sealed), def(hand.terms(), f.sealed));
    let (kp, kq) = (kept(&mut hand, p, ty, by_h), kept(&mut hand, q, ty, by_f));
    let (mut g, _, empty) = session();
    let (mut g, _, empty) = session();
    let (mut g, _, empty) = session();
    let (mut g, _, empty) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, _) = session();
    let (mut g, two, empty) = session();
    let (mut g, two, empty) = session();
    let (mut one, mut other) = (g.hand(), g.hand());
    let (mut p, mut foreign) = (Some(p), other.hand());
    let (of_two, of_empty) = (
    let (p, _) = promise(&mut g, "f", ty);
    let (p, _) = promise(&mut g, "f", ty);
    let (p, f) = promise(&mut g, "f", ty);
    let (p, f) = promise(&mut g, "f", ty);
    let (p, f) = promise(&mut g, "f", ty);
    let (p, f) = promise(&mut g, "f", ty);
    let (p, f) = promise(&mut g, "f", ty);
    let (promises, ids): (Vec<_>, Vec<_>) = (0..400)
    let (send, queue) = std::sync::mpsc::channel();
    let (ts, face) = (g.terms(), g.terms().add(Tm::CofSym(symbol.expect("υ"))));
    let (ty, a) = (
    let (ty, a) = (
    let (ty, b) = (of_two, def(hand.terms(), h.holder));
    let (ty, cost) = (sort(g.terms(), two, &[], &[]), &mut Default::default());
    let (ty, id) = (sort(g.terms(), empty, &[], &[]), g.reserve(0));
    let (walkers, hands): (Vec<Globals>, Vec<Globals>) = (
    let [a, b] = [0, 1].map(|k| point(g.terms(), two, k, &[]));
    let [a, b] = [0, 1].map(|k| point(hand.terms(), two, k, &[]));
    let a = point(g.terms(), two, 0, &[]);
    let a = point(hand.terms(), two, 0, &[]);
    let a = point(hand.terms(), two, 0, &[]);
    let a = point(hand.terms(), two, 0, &[]);
    let a = point(hand.terms(), two, 0, &[]);
    let again = of_two(&hand);
    let by_f = def(hand.terms(), f.sealed);
    let by_f = def(hand.terms(), sealed);
    let checked = checking.worker(StackBudget::UNLIMITED).check(item);
    let checking = g.begin_checking(&[&item]);
    let cost = &mut Default::default();
    let doors: [(&str, Call); 3] = [
    let early = g.add_owing(cost, "x", &[], ty).expect("x");
    let empty = g.add_data(&plain("Empty", vec![])).expect("Empty");
    let first = other.add_definition("x", &[], ty, b).expect("still free");
    let hand = g.hand();
    let hands: Vec<Globals> = (0..8).map(|_| g.hand()).collect();
    let holder = def(hand.terms(), f.holder);
    let holder = g.add_definition("f.@unfolding", &[], ty, def(g.terms(), early));
    let holder = g.add_owing(cost, &format!("δ{name}"), &[], ty).expect("δ");
    let is_a = Statement::Equal { ty, a, b: holder };
    let item = PreparedItem::Def(g.prepare_definition("x", &[], ty, a));
    let k = kept(&mut hand, p, ty, a);
    let kept = hand.done().expect("nothing is owing");
    let kq = kept(&mut hand, q, ty, by_f);
    let last = def(g.terms(), ids[399].sealed);
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut hand = g.hand();
    let mut made: Vec<(usize, Kept)> = std::thread::scope(|s| {
    let mut other = g.hand();
    let of_two = |g: &Globals| sort(g.terms(), two, &[], &[]);
    let other = (g.add_definition("Other", &[], universe, of_two(&g))).expect("Other");
    let other = hand.keep(&mut Default::default(), of_two, Some(a));
    let outer = g.add_definition("outer", &[], ty, a).expect("outer");
    let p = g.promise().expect("free names");
    let p = hand.done().expect("done").into_promise();
    let p = hand.done().expect_err("owing");
    let p = kp.install().expect_err("h is provisional");
    let panics = |f: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(f)).is_err();
    let promised = Promised {
    let q = kq.install().expect_err("f is gone");
    let q = kq.install().expect_err("f is provisional");
    let queue = std::sync::Mutex::new(promises.into_iter().enumerate());
    let queue = std::sync::Mutex::new(queue);
    let refused = g
    let refused = g.add_definition("false", &[], ty, tm).expect_err("gone");
    let refused = hand.keep(&mut Default::default(), by_name, Some(a));
    let refused = hand.keep(cost, ty, Some(by_f)).expect_err("a circle");
    let seal = ts.add(Tm::SubTy(ty, face, def(ts, holder.expect("holder"))));
    let seal = ts.add(Tm::SubTy(ty, ts.add(Tm::CofSym(symbol)), def(ts, holder)));
    let sealed = (g.add_sealed_definition(cost, "f", &[], seal)).expect("sealed");
    let sealed = (g.add_sealed_definition(cost, name, &[], seal)).expect("sealed");
    let stopped = hand
    let symbol = g.add_symbol(cost, "υf", g.terms().add(Tm::CofTop));
    let symbol = g.add_symbol(cost, &format!("υ{name}"), top).expect("υ");
    let tm = def(g.terms(), DefId(id));
    let top = g.terms().add(Tm::CofTop);
    let ts = g.terms();
    let two = g.add_data(&two).expect("Two");
    let two = plain("Two", vec![constant("a"), constant("b")]);
    let ty = of_two(&g);
    let ty = sort(g.terms(), empty, &[], &[]);
    let ty = sort(g.terms(), empty, &[], &[]);
    let ty = sort(g.terms(), empty, &[], &[]);
    let ty = sort(g.terms(), empty, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let ty = sort(g.terms(), two, &[], &[]);
    let universe = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    let use_f = def(g.terms(), f.sealed);
    let walk = |mut walker: Globals, module: usize, send: std::sync::mpsc::Sender<Job>| {
    let work = |mut hand: Globals| {
    let work = |mut hand: Globals| {
    let yes = hand
    let yes = hand.judge(&[], is_a).unwrap().expect("of the kept body");
    made.sort_by_key(|(k, _)| *k);
    sealed: DefId,
    std::thread::scope(|s| {
    symbol: DefId,
    ts.add(Tm::Def(d, levels(ts, &[])))
    type Call = fn(&mut Globals);
    type Job = (
    }
    }
    }
    }
    });
    });
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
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
//! A promise: definitions that stand by their statements while other threads check their bodies (`Globals::promise`).
/// `symbol υname`, `δname : ty` owing, `sealed name : ty [Υ υname ↦ δname]`.
/// A promise is kept by definitions that this hand checks, and by nothing else.
/// A session with `data Two = a | b` and `data Empty`.
/// A yes that read a kept body is nobody's: the promise may come to be kept with another.
/// Many hands at once, each writing terms, names and levels into the one arena.
/// The kernel behind has taken its type, and holds it still.
/// The name was free when the load's item was checked, and another hand has published it since.
/// Two walkers and six workers at once: promises are made, kept and installed while others are at work, with data types between.
fn a_body_cannot_name_its_own_statement_by_any_road() {
fn a_body_that_a_group_took_back_leaves_its_id_to_no_other() {
fn a_group_that_fails_takes_a_kept_body_back() {
fn a_holder_whose_body_is_refused_is_named_by_nothing() {
fn a_load_installs_nothing_under_a_name_that_another_hand_took_meanwhile() {
fn a_refused_call_of_promise_changes_nothing() {
fn a_yes_under_a_promise_is_of_no_session() {
fn an_earlier_promise_is_not_kept_by_a_seal_over_it() {
fn another_type_than_the_promised_one_is_refused_and_an_owing_body_stops() {
fn def(ts: &Terms, d: DefId) -> TmId {
fn hands_on_threads_make_what_one_thread_makes() {
fn kept(hand: &mut Globals, promise: Promise, ty: TmId, body: TmId) -> Kept {
fn one_pool_with_no_rounds() {
fn promise(g: &mut Globals, name: &str, ty: TmId) -> (Promise, Promised) {
fn session() -> (Globals, DataId, DataId) {
fn the_doors_that_a_promise_shuts_refuse_at_their_entry() {
fn the_promised_type_is_wanted_as_it_was_written() {
fn tokens_and_hands_are_not_to_be_mixed() {
fn two_hands_may_hold_one_name_until_one_publishes_it() {
fn two_promises_that_cite_each_other_both_stay_out() {
fn what_is_promised_is_seen_by_no_door_until_it_is_installed() {
fn what_owes_its_body_is_reported_where_it_is_seen_and_never_settles() {
fn what_stands_on_a_broken_promise_is_not_installed() {
struct Promised {
use antt_terms::globals::{Kept, PreparedItem, Promise, Statement};
use antt_terms::level::Level;
use antt_terms::store::Resource;
use antt_terms::syntax::{DataId, DefId, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use crate::common;
use crate::judged::{Decides, judged};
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
