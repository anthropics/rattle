




















                        name: "a".into(),
                        ty,
                    boundary: vec![],
                    dims: vec![],
                    fields: vec![FieldSig::Ext {
                    indices: vec![],
                    name: "c".into(),
                    name: "D".into(),
                    sort: 0,
                    target_indices: vec![],
                    }],
                "{i}, {under_a_binder}"
                cons: vec![ConSig {
                Err(ErrorKind::UnboundVariable),
                lam(ts, var(ts, i))
                level: Level::constant(0),
                level_names: vec![],
                params: vec![],
                said,
                sorts: vec![SortSig {
                var(ts, i)
                }],
                }],
            "a target too deep for an index",
            &mut judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            );
            [0],
            assert_eq!(
            beyond + 1,
            Face::End { dim: 5, end: false }.cof_tm(ts, 2);
            honest
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let said = g.add_data(&sig).map(|_| ()).map_err(|e| e.kind);
            let sig = DataSig {
            let ts = g.terms();
            let ty = if under_a_binder {
            occurs(ts, lam(ts, var(ts, 0)), LAST);
            rescope(ts, ts.add(Tm::App(var(ts, 0), var(ts, 5))), 1, &[0], 1);
            ts.shift(ts.add(Tm::App(var(ts, 0), var(ts, LAST))), 0, 1);
            |ts| var(ts, 0),
            } else {
            };
            };
        (
        ("a level past the target", free_under_a_binder, [1], 1),
        ("a variable past the source", |ts| var(ts, 5), [0], 1),
        ("cof_tm", |ts| {
        ("occurs", |ts| {
        ("rescope", |ts| {
        ("shift", |ts| {
        ("the same, no binder", |ts| var(ts, 0), [1], 1),
        ),
        ),
        assert!(refused.is_err(), "{what}");
        assert!(words.contains(NO_SUCH_PLACE), "{dim} of {dims}: {words}");
        assert!(words.contains(NO_SUCH_PLACE), "{what}: {words}");
        assert!(words.contains(PAST_THE_LAST), "{i} by {by}: {words}");
        Err(ErrorKind::TypeMismatch)
        for under_a_binder in [false, true] {
        id_with(
        let refused = catch_unwind(AssertUnwindSafe(|| call(g.terms())));
        let words = refusal(|ts| at_0(dim).cof_tm(ts, dims));
        let words = refusal(|ts| rescope(ts, term(ts), 1, &map, dst));
        let words = refusal(|ts| ts.shift(var(ts, i), 0, by));
        panic!("a face is an equation")
        panic!("a λ is shifted to a λ")
        return String::from("(it was not refused)");
        }
        }),
        }),
        }),
        }),
    );
    // (below the cutoff nothing is added, however much is asked for)
    // (the largest cutoff that a binder can still be entered under: the bound variable stays)
    // (the last index there is, and then one binder more)
    ];
    ];
    assert!(!occurs(g.terms(), lam(g.terms(), var(g.terms(), 0)), 0));
    assert!(occurs(g.terms(), lam(g.terms(), var(g.terms(), 1)), 0));
    assert!(words.contains(PAST_THE_LAST), "occurs: {words}");
    assert!(words.contains(PAST_THE_LAST), "pathp: {words}");
    assert!(words.contains(PAST_THE_LAST), "{words}");
    assert!(words.contains(PAST_THE_LAST), "{words}");
    assert_eq!(
    assert_eq!((backward.len(), backward.is_empty()), (0, true));
    assert_eq!(g.terms().get(i), Tm::Var(Ix(1)));
    assert_eq!(id_with(&mut g, |ts| lam(ts, var(ts, 0))), Ok(()));
    assert_eq!(ts.get(body), Tm::Var(Ix(0)));
    assert_eq!(ts.get(ts.shift(var(ts, 0), 0, LAST)), Tm::Var(Ix(LAST)));
    assert_eq!(ts.get(ts.shift(var(ts, 3), 4, LAST)), Tm::Var(Ix(3)));
    assert_eq!(ts.get(ts.shift(var(ts, LAST - 1), 0, 1)), Tm::Var(Ix(LAST)));
    for (dim, dims) in [(5, 2), (0, (1usize << 32) + 1)] {
    for (i, by) in [(LAST, 1), (LAST - 1, 5), (7, LAST)] {
    for (what, call) in calls {
    for (what, term, map, dst) in calls {
    for i in [LAST, LAST - 1] {
    let at_0 = |dim| Face::End { dim, end: false };
    let backward = Block { start: 1, end: 0 };
    let beyond = 1usize << 32;
    let body = lam(ts, inner(ts));
    let calls: [Call; 4] = [
    let calls: [Call; 4] = [
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| call(g.terms()))) else {
    let free_under_a_binder = |ts: &Terms| lam(ts, var(ts, 1));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let honest = |ts: &Terms| rescope(ts, free_under_a_binder(ts), 1, &[0], 1);
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let said = g.add_definition("id", &[], ty, body);
    let Tm::CofEq(i, _) = g.terms().get(at_0(0).cof_tm(g.terms(), 2)) else {
    let Tm::Lam(_, body) = ts.get(ts.shift(lam(ts, var(ts, 0)), LAST - 1, 1)) else {
    let to_a = ts.add(Tm::Pi(ts.name("x"), var(ts, 0), var(ts, 1)));
    let ts = g.terms();
    let ts = g.terms();
    let ty = ts.add(Tm::Pi(ts.name("A"), type0(ts), to_a));
    let words = panic.downcast_ref::<String>().cloned();
    let words = refusal(|ts| occurs(ts, lam(ts, var(ts, 0)), LAST));
    let words = refusal(|ts| rescope(ts, free_under_a_binder(ts), 1, &[0], beyond));
    let words = refusal(|ts| ts.pathp(ts.name("i"), var(ts, 0), var(ts, LAST), var(ts, 0)));
    let words = refusal(|ts| ts.shift(lam(ts, var(ts, 0)), LAST, 1));
    said.map(|_| ()).map_err(|e| e.kind)
    ts.add(Tm::Lam(ts.name("x"), body))
    ts.add(Tm::Type(ts.level(Level::constant(0))))
    ts.add(Tm::Var(Ix(i)))
    type Call = (&'static str, fn(&Terms) -> TmId, [usize; 1], usize);
    type Call = (&'static str, fn(&Terms));
    words.unwrap_or_else(|| (*panic.downcast_ref::<&str>().expect("a message")).into())
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Var(0)`, which is not the term meant, and a door that refuses the first admits the second.
//! A de Bruijn index is a `u32`, and `Ix`'s field is public, so a Rust caller can write the largest
//! build.
//! one. If a sum that passes it wrapped, `shift(Var(u32::MAX), 0, 1)` would be
//! Such a sum is refused in words, in every
/// 2³² − 1 nodes.
/// `Block`'s fields are public too. One that ends before it starts holds nothing, and not
/// `id : (A : Type 0) → A → A` with the body `λ A. inner`, at the checked door.
/// `rescope` sends the variable at a level of one context to a level of another, and both are the
/// A face's fields are public, and so is the number of dimensions that it is written over.
/// bound one, and the door would take as `λ A x. x` what it refuses under the honest map.
/// caller's numbers. A level that the target context does not have must not come out as another
/// caller. Wrapped to 0 under the first binder, it took the bound variable for the one asked about.
/// Every refusal ends "the session can be used as before". One session meets each kind in turn, the
/// first after it has built part of its answer, and then admits a definition.
/// holds every term of a signature to its context first, and refuses as for any unbound variable.
/// The data door's derivations add to indices too. No index of a caller's reaches them: the door
/// The spelling of a path type weakens its endpoints under a binder.
/// The words with which `call` is refused.
/// Under a binder the cutoff is one more. Wrapped to 0, it let the BOUND variable be raised.
/// variable: with `map [1]` into a context of one, the FREE variable of `λ. Var(1)` would become the
/// What walks a term with a count of the binders entered takes the count it starts from from its
const LAST: u32 = u32::MAX;
const NO_SUCH_PLACE: &str = "that a de Bruijn index can name";
const PAST_THE_LAST: &str = "the largest index, depth or place there is";
fn a_block_that_ends_before_it_starts_is_empty() {
fn a_count_of_binders_raised_past_the_last_is_refused() {
fn a_cutoff_raised_past_the_last_is_refused() {
fn a_face_refuses_a_dimension_that_the_constructor_does_not_have() {
fn after_each_refusal_the_session_admits_as_before() {
fn an_index_raised_past_the_last_is_refused() {
fn id_with(g: &mut Globals, inner: impl FnOnce(&Terms) -> TmId) -> Result<(), ErrorKind> {
fn lam(ts: &Terms, body: TmId) -> TmId {
fn refusal<T>(call: impl FnOnce(&Terms) -> T) -> String {
fn rescope_refuses_a_place_that_a_context_does_not_have() {
fn the_data_door_refuses_the_last_indices_before_it_derives() {
fn the_path_spelling_refuses_an_endpoint_at_the_last_index() {
fn type0(ts: &Terms) -> TmId {
fn var(ts: &Terms, i: u32) -> TmId {
fn what_fits_is_shifted_as_before() {
use antt_terms::data::{ConSig, DataSig, Face, FieldSig, SortSig, rescope};
use antt_terms::level::Level;
use antt_terms::syntax::{Block, Ix, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use antt_text::print;
use crate::judged::judged;
use print::occurs;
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
