// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 11 from text, through the model's reader and the whole crate. The texts lie under
//! `tests/fx/pools`, each read after `Declared.antt`.

use std::rc::Rc;

use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::text::Function;
use crate::why::{Ended, ReachStart, Why};
use crate::{rec, tree};

/// What the crate says of `text`, read after the declarations: the refusal, if it refuses.
fn compiled(text: &str, second_run: bool) -> (Program, Option<Why<M>>) {
    let mut p = Program::new();
    let serve: Serve = Rc::new(rec::serve);
    let mut refusal = None;
    let mut compile = |m: &mut Model, f: &Function<M>| {
        tree::compile(m, f).map_err(|ended| match ended {
            Ended::Stopped(_) => panic!("a stop"),
            Ended::Refused(failed) => {
                let why = failed.into_parts().0;
                let name = why.name().to_owned();
                refusal = Some(why);
                name
            }
        })
    };
    let declared = include_str!("../../tests/fx/pools/Declared.antt");
    (p.read(declared, &serve, &mut compile)).expect("the declarations are read");
    p.m.second_run = second_run;
    let said = p.read(text, &serve, &mut compile);
    assert_eq!(said.is_err(), refusal.is_some(), "{said:?}");
    (p, refusal)
}

fn said(text: &str) -> Result<(), &'static str> {
    compiled(text, false)
        .1
        .map_or(Ok(()), |why| Err(why.name()))
}

// ---- 11.3, "Beneath a split at a higher inductive type", beneath TWO such splits

/// A recursion on a later argument at a type with no `Below`, so by `ind` at its own split, beneath two, and three, splits
/// at types with a path constructor (as in the fixture hits/LineHypothesisTrailingInterval, `sq`). A dimension or a field of
/// the INNER split's case is an earlier place, as one of the outermost's is: a neighbor's clause writes another
/// constructor in that column, and its call is not read there.
#[test]
fn a_later_argument_is_recursed_on_beneath_two_splits_at_higher_inductive_types() {
    for text in [
        include_str!("../../tests/fx/pools/sq-plain.antt"),
        include_str!("../../tests/fx/pools/sq-two-circles.antt"),
        include_str!("../../tests/fx/pools/sq-three-circles.antt"),
        include_str!("../../tests/fx/pools/sq-susp-inner.antt"),
        // with an argument between the splits and y, which is later than both: no call varies it; all do
        include_str!("../../tests/fx/pools/sq-none-varies-a-later-place.antt"),
        include_str!("../../tests/fx/pools/sq-all-vary-a-later-place.antt"),
    ] {
        assert_eq!(said(text), Ok(()), "{text}");
    }
}

/// (b), beneath two splits: in the case `merid a i` of the INNER split the tree splits a, a field of that case, with n live.
/// No later candidate is taken at that node, as none is where the suspension is the only such split: inside each copy
/// N splits n, and the node is `ind n`, as in `north`. (Taken there it is `rec n` above the split of a, and a face refuses.)
#[test]
fn no_later_candidate_is_taken_at_a_node_on_a_field_of_the_inner_splits_case() {
    for text in [
        include_str!("../../tests/fx/pools/pl1-one-split.antt"),
        include_str!("../../tests/fx/pools/pl1-beneath-a-circle.antt"),
        include_str!("../../tests/fx/pools/pl1-circle-after.antt"),
    ] {
