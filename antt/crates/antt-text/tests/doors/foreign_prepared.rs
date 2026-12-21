// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A prepared item belongs to the session that prepared it: its terms are indices into THAT
//! session's arena, so every door that takes one refuses another session's item, in release
//! builds too.
use crate::build::*;
use antt_terms::globals::PreparedItem;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
fn thm(g: &mut Globals) -> antt_terms::globals::PreparedDef {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.prepare_definition("thm", &[], t, b)
}

fn unit_record() -> antt_terms::record::RecordSig {
    antt_terms::record::RecordSig {
        name: "Top".into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

/// What a refusal said (a formatted `assert!` panics with a `String`).
fn words(refusal: &(dyn std::any::Any + Send)) -> &str {
    refusal
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| refusal.downcast_ref::<&str>().copied())
        .unwrap_or("")
}

/// Two fresh sessions hold the same prelude, so an item prepared by `a` names indices that `b`
/// also has (after `b` builds two nodes there, in its OPEN segment).
#[test]
#[should_panic(
    expected = "Globals::begin_checking: the prepared item `thm` was prepared by ANOTHER SESSION"
)]
fn a_definition_prepared_by_another_session_is_refused() {
    let (mut a, mut b) = (globals(), globals());
    let item = PreparedItem::Def(thm(&mut a));
    let _ = (ty(&b, 1), ty(&b, 0));
    let _ = b.begin_checking(&[&item]);
}

/// A data declaration's DERIVED terms (sorts, constructors, eliminators) are built by
/// `prepare_data` in the preparing session's arena and never derived again by the
/// check; in another session they would be whatever sits there.
#[test]
#[should_panic(
    expected = "Globals::begin_checking: the prepared item `ℕ` was prepared by ANOTHER SESSION"
)]
fn a_load_refuses_another_sessions_item_when_it_begins() {
    let (mut a, mut b) = (globals(), globals());
    let item = PreparedItem::Data(a.prepare_data(super::data::nat_sig()));
    let _ = b.begin_checking(&[&item]);
}

#[test]
#[should_panic(expected = "Worker::check: the prepared item `Top` was prepared by ANOTHER SESSION")]
fn a_loads_worker_refuses_another_sessions_item() {
    let (mut a, mut b) = (globals(), globals());
    let foreign = PreparedItem::Record(a.prepare_record(&unit_record()));
    let own = PreparedItem::Def(thm(&mut b));
    let checking = b.begin_checking(&[&own]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(foreign);
}

#[test]
#[should_panic(
    expected = "Worker::admit_trusted: the prepared item `thm` was prepared by ANOTHER SESSION"
)]
fn trusted_admission_refuses_another_sessions_item() {
    let (mut a, mut b) = (globals(), globals());
    let foreign = PreparedItem::Def(thm(&mut a));
    let own = PreparedItem::Def(thm(&mut b));
    let checking = b.begin_checking(&[&own]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            foreign,
        );
}

type Maker = fn(&mut Globals) -> PreparedItem;

/// The seven kinds of prepared item, each made by `g`.
const ITEMS: [(&str, Maker); 7] = [
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a definition with no body", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
    }),
    ("a sealed constant", |g| {
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let t = g.terms().add(Tm::SubTy(a, top, u));
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
    }),
    ("a proposition symbol", |g| {
        let top = g.terms().add(Tm::CofTop);
        PreparedItem::Def(g.prepare_symbol("sym", top))
    }),
    ("a definition whose body is withheld", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
    }),
    ("a data declaration", |g| {
        PreparedItem::Data(g.prepare_data(super::data::nat_sig()))
    }),
    ("a record", |g| {
        PreparedItem::Record(g.prepare_record(&unit_record()))
    }),
];

/// What `door` said in refusing (it must panic).
fn refusal(door: impl FnOnce()) -> String {
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(door))
        .expect_err("another session's thing is refused");
    words(&*refused).to_string()
}

/// Each kind of item of a session that is gone, at each door that takes an item, of a
/// later session: refused in the words of the session check. The later session then admits its own.
#[test]
fn a_dead_sessions_item_is_refused_at_every_door() {
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    for (kind, make) in ITEMS {
        for door in [
            "Worker::check",
            "Worker::admit_trusted",
            "Worker::check on another thread",
        ] {
            let item = make(&mut globals());
            let mut b = globals();
            let said = refusal(|| drop(b.begin_checking(&[&item])));
            assert!(said.contains("ANOTHER SESSION"), "{kind}: {said}");
            let own = PreparedItem::Def(thm(&mut b));
            let l = b.begin_checking(&[&own]);
            let said = refusal(|| match door {
                "Worker::check" => drop(l.worker(unlimited).check(item)),
                "Worker::admit_trusted" => drop(l.worker(unlimited).admit_trusted(grant(), item)),
                _ => std::thread::scope(|s| {
                    let on_a_thread = s.spawn(|| drop(l.worker(unlimited).check(item)));
                    std::panic::resume_unwind(on_a_thread.join().expect_err("refused there"))
                }),
            });
            assert!(said.contains("ANOTHER SESSION"), "{kind} at {door}: {said}");
            // the refusal changed nothing: b still admits its own item
            l.worker(unlimited).check(own).verdict.expect("b's own");
            assert_eq!(b.finish_checking(l), 1, "{kind} at {door}");
        }
    }
}

/// A load of a session that is gone: a later session does not finish it, and its worker does not
/// take the later session's item.
#[test]
fn a_dead_sessions_load_is_anothers() {
    let load = {
        let mut a = globals();
        let item = PreparedItem::Def(thm(&mut a));
        a.begin_checking(&[&item])
    };
    let mut b = globals();
    let own = PreparedItem::Def(thm(&mut b));
    let said = refusal(|| drop(load.worker(antt_terms::StackBudget::UNLIMITED).check(own)));
    assert!(said.contains("ANOTHER SESSION"), "{said}");
    let said = refusal(|| {
        let _ = b.finish_checking(load);
    });
    assert!(said.contains("begun on another session"), "{said}");
}

/// The same session's own items go through a load's doors.
#[test]
fn a_sessions_own_items_are_admitted_at_every_door() {
    let mut g = globals();
    let items = [
        PreparedItem::Def(thm(&mut g)),
        PreparedItem::Data(g.prepare_data(super::data::nat_sig())),
        PreparedItem::Record(g.prepare_record(&unit_record())),
    ];
    common::loaded(&mut g, items).expect("thm, ℕ and Top");
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let item = PreparedItem::Def(g.prepare_definition("thm2", &[], t, b));
    let checking = g.begin_checking(&[&item]);
    let out = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(item);
    out.verdict.expect("thm2 checks");
    assert_eq!(g.finish_checking(checking), 1);
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let item = PreparedItem::Def(g.prepare_definition("thm3", &[], t, b));
    let checking = g.begin_checking(&[&item]);
    checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
