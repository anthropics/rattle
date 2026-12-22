



























                    let on_a_thread = s.spawn(|| drop(l.worker(unlimited).check(item)));
                    std::panic::resume_unwind(on_a_thread.join().expect_err("refused there"))
                "Worker::admit_trusted" => drop(l.worker(unlimited).admit_trusted(grant(), item)),
                "Worker::check" => drop(l.worker(unlimited).check(item)),
                _ => std::thread::scope(|s| {
                }),
            "Worker::admit_trusted",
            "Worker::check on another thread",
            "Worker::check",
            // the refusal changed nothing: b still admits its own item
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            assert!(said.contains("ANOTHER SESSION"), "{kind} at {door}: {said}");
            assert!(said.contains("ANOTHER SESSION"), "{kind}: {said}");
            assert_eq!(b.finish_checking(l), 1, "{kind} at {door}");
            foreign,
            item,
            l.worker(unlimited).check(own).verdict.expect("b's own");
            let item = make(&mut globals());
            let l = b.begin_checking(&[&own]);
            let mut b = globals();
            let own = PreparedItem::Def(thm(&mut b));
            let said = refusal(|| drop(b.begin_checking(&[&item])));
            let said = refusal(|| match door {
            stale,
            });
        "a spent id was issued again"
        )
        );
        );
        .admit_trusted(
        .admit_trusted(
        .admit_trusted(
        .check(foreign);
        .check(item);
        .check(late);
        .check(left_out);
        .check(stale);
        .downcast_ref::<String>()
        .expect("thm3 is admitted on trust");
        .expect_err("another session's thing is refused");
        .map(String::as_str)
        .or_else(|| refusal.downcast_ref::<&str>().copied())
        .unwrap_or("")
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        .worker(antt_terms::StackBudget::UNLIMITED)
        ] {
        a.begin_checking(&[&item])
        fields: vec![],
        for door in [
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let _ = b.finish_checking(load);
        let item = PreparedItem::Def(thm(&mut a));
        let mut a = globals();
        let t = g.terms().add(Tm::SubTy(a, top, u));
        let t = ty(g, 1);
        let t = ty(g, 1);
        let top = g.terms().add(Tm::CofTop);
        level: Level::constant(0),
        level_names: vec![],
        name: "Top".into(),
        params: vec![],
        PreparedItem::Data(g.prepare_data(super::data::nat_sig()))
        PreparedItem::Data(g.prepare_data(super::data::nat_sig())),
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
        PreparedItem::Def(g.prepare_symbol("sym", top))
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
        PreparedItem::Def(thm(&mut g)),
        PreparedItem::Record(g.prepare_record(&unit_record()))
        PreparedItem::Record(g.prepare_record(&unit_record())),
        stale.item() != a.item() && stale.item() != x.item(),
        }
    ("a data declaration", |g| {
    ("a definition whose body is withheld", |g| {
    ("a definition with no body", |g| {
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a proposition symbol", |g| {
    ("a record", |g| {
    ("a sealed constant", |g| {
    );
    ];
    antt_terms::record::RecordSig {
    assert!(
    assert!(said.contains("ANOTHER SESSION"), "{said}");
    assert!(said.contains("begun on another session"), "{said}");
    assert_eq!(g.finish_checking(checking), 1);
    assert_eq!(g.finish_checking(checking), 1);
    checking
    common::loaded(&mut g, items).expect("thm, ℕ and Top");
    expected = "begin_checking: the prepared item `clash` was prepared before its id was spent"
    expected = "begin_checking: the prepared item `late` was prepared before its id was spent"
    expected = "begin_checking: the prepared item `x` was prepared before its id was spent"
    expected = "Globals::add_definition: called while a load of this session is being checked"
    expected = "Globals::begin_checking: the prepared item `thm` was prepared by ANOTHER SESSION"
    expected = "Globals::begin_checking: the prepared item `ℕ` was prepared by ANOTHER SESSION"
    expected = "Worker::admit_trusted: the prepared item `thm` was prepared by ANOTHER SESSION"
    expected = "Worker::admit_trusted: the prepared item `x` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH"
    expected = "Worker::check: the prepared item `x` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH"
    for (kind, make) in ITEMS {
    g.abandon_prepared();
    g.abandon_prepared();
    g.abandon_prepared();
    g.abandon_prepared();
    g.abandon_prepared();
    g.abandon_prepared();
    g.prepare_definition("thm", &[], t, b)
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
    let (mut a, mut b) = (globals(), globals());
    let (mut a, mut b) = (globals(), globals());
    let (mut a, mut b) = (globals(), globals());
    let (mut a, mut b) = (globals(), globals());
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let (t, b) = (ty(g, 1), ty(g, 0));
    let _ = (ty(&b, 1), ty(&b, 0));
    let _ = b.begin_checking(&[&item]);
    let _ = b.begin_checking(&[&item]);
    let _ = checking
    let _ = checking
    let _ = checking
    let _ = checking
    let _ = checking
    let _ = checking
    let _ = g.add_definition("late", &[], t, b);
    let _ = g.begin_checking(&[&a, &a]);
    let _ = g.begin_checking(&[&a, &x, &stale]);
    let _ = g.begin_checking(&[&late]);
    let _ = g.begin_checking(&[&later, &first]);
    let _ = g.begin_checking(&[&nat, &a]);
    let _ = g.begin_checking(&[&record, &def]);
    let _ = g.begin_checking(&[&stale, &record]);
    let _checking = g.begin_checking(&[&a]);
    let _checking = g.begin_checking(&[]);
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let checking = b.begin_checking(&[&own]);
    let checking = b.begin_checking(&[&own]);
    let checking = g.begin_checking(&[&a, &x]);
    let checking = g.begin_checking(&[&a]);
    let checking = g.begin_checking(&[&item]);
    let checking = g.begin_checking(&[&item]);
    let checking = g.begin_checking(&[&own]);
    let checking = g.begin_checking(&[&own]);
    let def = PreparedItem::Def(g.prepare_definition("clash", &[], t, b));
    let first = PreparedItem::Def(g.prepare_definition("first", &[], t, b));
    let foreign = PreparedItem::Def(thm(&mut a));
    let foreign = PreparedItem::Record(a.prepare_record(&unit_record()));
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    let item = PreparedItem::Data(a.prepare_data(super::data::nat_sig()));
    let item = PreparedItem::Def(g.prepare_definition("thm2", &[], t, b));
    let item = PreparedItem::Def(g.prepare_definition("thm3", &[], t, b));
    let item = PreparedItem::Def(thm(&mut a));
    let items = [
    let late = PreparedItem::Def(g.prepare_definition("late", &[], t, b));
    let late = PreparedItem::Def(g.prepare_definition("late", &[], t, b));
    let later = PreparedItem::Def(g.prepare_definition("later", &[], t, b));
    let left_out = PreparedItem::Def(g.prepare_definition("left_out", &[], t, b));
    let load = {
    let mut b = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut g = globals();
    let mut sig = unit_record();
    let mut sig = unit_record();
    let nat = PreparedItem::Data(g.prepare_data(super::data::nat_sig()));
    let out = checking
    let own = PreparedItem::Def(thm(&mut b));
    let own = PreparedItem::Def(thm(&mut b));
    let own = PreparedItem::Def(thm(&mut b));
    let own = PreparedItem::Def(thm(&mut g));
    let own = PreparedItem::Def(thm(&mut g));
    let record = PreparedItem::Record(g.prepare_record(&sig));
    let record = PreparedItem::Record(g.prepare_record(&sig));
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(door))
    let said = refusal(|| drop(load.worker(antt_terms::StackBudget::UNLIMITED).check(own)));
    let said = refusal(|| {
    let stale = PreparedItem::Def(g.prepare_definition("clash", &[], t, b));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let x = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    let x = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    out.verdict.expect("thm2 checks");
    refusal
    sig.name = "clash".into();
    sig.name = "clash".into();
    words(&*refused).to_string()
    }
    }
    }),
    }),
    }),
    }),
    }),
    }),
    });
    };
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(
#[should_panic(expected = "abandon_prepared: a load of this session is being checked")]
#[should_panic(expected = "begin_checking: the data declaration `ℕ` is LISTED OUT OF ITS PLACE")]
#[should_panic(expected = "begin_checking: the definition `a` is LISTED OUT OF ITS PLACE")]
#[should_panic(expected = "begin_checking: the definition `later` is LISTED OUT OF ITS PLACE")]
#[should_panic(expected = "begin_checking: the record `clash` is LISTED OUT OF ITS PLACE")]
#[should_panic(expected = "NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH")]
#[should_panic(expected = "NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH")]
#[should_panic(expected = "Worker::check: the prepared item `Top` was prepared by ANOTHER SESSION")]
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
#[test]
)]
)]
)]
)]
)]
)]
)]
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A prepared item belongs to the session that prepared it: its terms are indices into THAT
//! builds too.
//! session's arena, so every door that takes one refuses another session's item, in release
/// "which items is this one built against" from depending on what was prepared and abandoned
/// `a_loads_worker_takes_only_the_items_it_was_begun_with` is put IN the list, after the load's
/// `a_loads_worker_takes_only_the_items_it_was_begun_with` is refused there too, before its scope pass or anything else runs.
/// `abandon_prepared` while a load is being checked would hand the load's ids out again.
/// `begin_checking`: the same worded refusal, not whatever its unlisted id happens to meet.
/// `prepare_data` in the preparing session's arena and never derived again by the
/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
/// A data declaration's DERIVED terms (sorts, constructors, eliminators) are built by
/// A load checks exactly the items it was begun with. An item of the SAME session that is not one
/// A load of a session that is gone: a later session does not finish it, and its worker does not
/// A load's LIST is held to the order the items were prepared in, each once, in release builds
/// A one-shot door while a load is being checked is refused at its entry, before it writes. The load
/// A stale item listed alone: `late` is kept across `abandon_prepared`, which spent its id, and is
/// also has (after `b` builds two nodes there, in its OPEN segment).
/// And a list in another order than the `prepare_…` calls: installed by position, `later` would
/// And a stale item of one kind beside a fresh item of another, in an order that looks right:
/// And for an item prepared BEFORE the load began but left out of the list handed to
/// become the definition that terms built against `first`'s id name.
/// between.)
/// check; in another session they would be whatever sits there.
/// Each kind of item of a session that is gone, at each door that takes an item, of a
/// find the name free, and both would be installed.
/// here was begun with an empty list, so no prepared item is outstanding to refuse it by.
/// later session: refused in the words of the session check. The later session then admits its own.
/// of them is refused: here a prepared `x` that was kept past `abandon_prepared`. Its id is spent,
/// One item listed twice: its second place is not where it was prepared.
/// own two: every checked item would then be "of the load", two of them named `x`.
/// refused by its serial, in the words for what the caller did. (Refusing every stale item keeps
/// so it is the id of neither of the load's items, one of which is named `x` too.
/// take the later session's item.
/// The on-trust door of a load holds the same line: the stale `x` of
/// The order is held ACROSS kinds too: an item's names are judged against what was before it
/// The refusal's words for a data declaration: named by its first sort, called what it is.
/// The same for an item prepared AFTER the load began: it is not on the board at all.
/// The same session's own items go through a load's doors.
/// The seven kinds of prepared item, each made by `g`.
/// the stale definition is refused by its serial.
/// too: `finish_checking` installs by position in it. Here the stale `x` of
/// Two fresh sessions hold the same prelude, so an item prepared by `a` names indices that `b`
/// What `door` said in refusing (it must panic).
/// What a refusal said (a formatted `assert!` panics with a `String`).
/// when it was prepared, so a definition and a record of one name listed record-first would each
];
const ITEMS: [(&str, Maker); 7] = [
fn a_data_declaration_listed_out_of_its_place_is_named_by_its_first_sort() {
fn a_dead_sessions_item_is_refused_at_every_door() {
fn a_dead_sessions_load_is_anothers() {
fn a_definition_prepared_by_another_session_is_refused() {
fn a_list_out_of_order_is_refused_where_the_load_begins() {
fn a_load_refuses_another_sessions_item_when_it_begins() {
fn a_loads_on_trust_door_takes_only_the_items_it_was_begun_with() {
fn a_loads_worker_refuses_another_sessions_item() {
fn a_loads_worker_takes_only_the_items_it_was_begun_with() {
fn a_one_shot_door_while_a_load_is_being_checked_is_refused_at_entry() {
fn a_sessions_own_items_are_admitted_at_every_door() {
fn a_stale_item_listed_alone_is_refused_where_the_load_begins() {
fn a_stale_item_listed_in_the_load_is_refused_where_the_load_begins() {
fn a_stale_item_of_another_kind_listed_before_a_fresh_one_is_refused_where_the_load_begins() {
fn abandoning_while_a_load_is_being_checked_is_refused() {
fn an_item_left_out_of_the_loads_list_is_not_of_it() {
fn an_item_listed_twice_is_refused_where_the_load_begins() {
fn an_item_prepared_after_the_load_began_is_not_of_it() {
fn kinds_listed_in_another_order_than_prepared_are_refused_where_the_load_begins() {
fn refusal(door: impl FnOnce()) -> String {
fn thm(g: &mut Globals) -> antt_terms::globals::PreparedDef {
fn trusted_admission_refuses_another_sessions_item() {
fn ty(g: &Globals, l: u32) -> TmId {
fn unit_record() -> antt_terms::record::RecordSig {
fn words(refusal: &(dyn std::any::Any + Send)) -> &str {
type Maker = fn(&mut Globals) -> PreparedItem;
use antt_terms::globals::PreparedItem;
use crate::build::*;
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
}
