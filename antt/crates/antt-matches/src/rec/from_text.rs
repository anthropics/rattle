













                let name = why.name().to_owned();
                let why = failed.into_parts().0;
                name
                refusal = Some(why);
            ..
            Ended::Refused(failed) => {
            Ended::Stopped(_) => panic!("a stop"),
            false,
            include_str!("../../tests/fx/pools/named-before-the-explicit-that-it-follows.antt"),
            include_str!("../../tests/fx/pools/named-too-late-after-a-name.antt"),
            include_str!("../../tests/fx/pools/named-too-late-after-an-explicit.antt"),
            panic!("11.5's premise 1 should refuse")
            panic!("4.6 should refuse {text}")
            starts_there_for: ReachStart::Call { one_element, .. },
            true,
            true,
            }
        (
        (
        (
        ),
        ),
        ),
        .1
        .map_or(Ok(()), |why| Err(why.name()))
        // The first run notes that something was left unsought, without which there is no second.
        // with an argument between the splits and y, which is later than both: no call varies it; all do
        assert_eq!(one_element, wanted);
        assert_eq!(p.m.unsought.get(), !second_run);
        assert_eq!(said(text), Ok(()), "{text}");
        assert_eq!(said(text), Ok(()), "{text}");
        assert_eq!(said(text), Ok(()), "{text}");
        assert_eq!(too_late, late, "{text}");
        else {
        include_str!("../../tests/fx/pools/named-in-order-one-left-out.antt"),
        include_str!("../../tests/fx/pools/named-in-order.antt"),
        include_str!("../../tests/fx/pools/pl1-beneath-a-circle.antt"),
        include_str!("../../tests/fx/pools/pl1-circle-after.antt"),
        include_str!("../../tests/fx/pools/pl1-one-split.antt"),
        include_str!("../../tests/fx/pools/sq-all-vary-a-later-place.antt"),
        include_str!("../../tests/fx/pools/sq-none-varies-a-later-place.antt"),
        include_str!("../../tests/fx/pools/sq-plain.antt"),
        include_str!("../../tests/fx/pools/sq-susp-inner.antt"),
        include_str!("../../tests/fx/pools/sq-three-circles.antt"),
        include_str!("../../tests/fx/pools/sq-two-circles.antt"),
        let (p, refusal) = compiled(text, second_run);
        let Some(Why::NamedOutOfOrder { too_late, .. }) = compiled(text, false).1 else {
        let Some(Why::ParametersInTheReach {
        tree::compile(m, f).map_err(|ended| match ended {
        })
        }) = refusal
        };
        };
    (p, refusal)
    (p.read(declared, &serve, &mut compile)).expect("the declarations are read");
    ] {
    ] {
    ] {
    ] {
    assert_eq!(said(text), Err("FaceNotMet"));
    assert_eq!(said(text), Err("ReachNotMovable"));
    assert_eq!(said.is_err(), refusal.is_some(), "{said:?}");
    compiled(text, false)
    for (text, late) in [
    for (text, second_run, wanted) in [(one, false, false), (one, true, true), (more, true, false)]
    for text in [
    for text in [
    for text in [
    let declared = include_str!("../../tests/fx/pools/Declared.antt");
    let more = include_str!("../../tests/fx/pools/another-text-at-more-than-one.antt");
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut p = Program::new();
    let mut refusal = None;
    let one = include_str!("../../tests/fx/pools/another-text-at-one-element.antt");
    let said = p.read(text, &serve, &mut compile);
    let serve: Serve = Rc::new(rec::serve);
    let text = include_str!("../../tests/fx/pools/sq-differ-at-a-later-place.antt");
    let text = include_str!("../../tests/fx/pools/sq-varies-the-inner-dimension.antt");
    p.m.second_run = second_run;
    {
    }
    }
    }
    }
    }
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// ---- 11.3, "Beneath a split at a higher inductive type", beneath TWO such splits
// ---- 11.5: the words where a call's text starts the reach
// ---- two rules of the surface, which read the text and a declaration alone
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `tests/fx/pools`, each read after `Declared.antt`.
//! Section 11 from text, through the model's reader and the whole crate. The texts lie under
/// (b), beneath two splits: in the case `merid a i` of the INNER split the tree splits a, a field of that case, with n live.
/// 4.6: the names of a constructor's implicit fields stand in the type's order, among themselves and among the explicit
/// A recursion on a later argument at a type with no `Below`, so by `ind` at its own split, beneath two, and three, splits
/// at types with a path constructor (as in the fixture hits/LineHypothesisTrailingInterval, `sq`). A dimension or a field of
/// at v, and a parameter of y's type stands in it. The refusal says, in the second run, that v's type has one element.
/// constructor in that column, and its call is not read there.
/// four cases one reach, and the bodies then differ on a face, as they do in the text.
/// N splits n, and the node is `ind n`, as in `north`. (Taken there it is `rec n` above the split of a, and a face refuses.)
/// No later candidate is taken at that node, as none is where the suspension is the only such split: inside each copy
/// One case's call varies an argument that is later than both splits, and its neighbors' do not: the pool gives all
/// patterns. (Under a written motive: `elim::tests`. The model's reader makes a local `elim` itself.)
/// the INNER split's case is an earlier place, as one of the outermost's is: a neighbor's clause writes another
/// What the crate says of `text`, read after the declarations: the refusal, if it refuses.
/// Whether a call repeats is read off its text (11.2): `record {}` at `v : Unit` is another text than `v`, the reach starts
fn a_cases_own_call_that_varies_the_inner_cubes_dimension_draws_the_reach_over_the_cube() {
fn a_constructors_implicit_fields_are_named_in_the_types_order() {
fn a_later_argument_is_recursed_on_beneath_two_splits_at_higher_inductive_types() {
fn a_refusal_says_that_the_entry_at_which_a_call_starts_the_reach_has_one_element() {
fn cases_whose_calls_differ_at_a_later_place_do_not_meet_their_faces() {
fn compiled(text: &str, second_run: bool) -> (Program, Option<Why<M>>) {
fn no_later_candidate_is_taken_at_a_node_on_a_field_of_the_inner_splits_case() {
fn said(text: &str) -> Result<(), &'static str> {
use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::text::Function;
use crate::why::{Ended, ReachStart, Why};
use crate::{rec, tree};
use std::rc::Rc;
}
}
}
}
}
}
}
}
