// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recursion, and what a match waits for (sections 11, 12, 13 and 16): samples of their refusals.

use super::{Advice, Sample, Terms, asked, call, declared, name, of_an_elim, of_f, place, sample};
use super::{held_to_the_form, pinned};
use crate::matter::clauses::{Open, Undetermined};
use crate::matter::matches::{
    Across, Bar, Call, ClosedBy, Column, Cut, Descent, HeadKind, Of, Passed, PassedWhy, PatPlace,
    PatStep, Premise, Pulls, ReachStart, Rule, TargetPlace, WrittenAs,
};
use crate::matter::not_structural::Finding as Recursion;
use crate::matter::reason::{Origin, Reason, StandsFor};
use crate::matter::{MetaName, NotYet, Outstanding, cannot_infer, expected_record};

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, MayNotBear, None as NoAdvice};
    let column = |column: u32| PatPlace {
        argument: column,
        path: Vec::new(),
    };
    let by_a_call = || {
        Box::new(ReachStart::Call {
            call: *call("f (suc a) n", Some("f")),
            place: column(1),
            one_element: false,
        })
    };
    let by_a_call_at_one_element = || {
        Box::new(ReachStart::Call {
            call: *call("f (record {}) n", Some("f")),
            place: column(1),
            one_element: true,
        })
    };
    let by_an_index = || {
        Box::new(ReachStart::Index {
            place: TargetPlace {
                index: 1,
                path: Vec::new(),
            },
        })
    };
    let parameters = |starts: Box<ReachStart>, first: Option<&str>| {
        Recursion::MatchParameterDependsOnWhatTheRecursionGeneralizes {
            of: of_f(),
            recursed_on: s.boxed("x"),
            generalizes_from: s.boxed("a"),
            starts_there_for: starts,
            parameter: 1,
            not_before: s.not_before("a", first),
        }
    };
    let not_structural =
        |passed: Vec<Passed>, bound_by_a_local_elim: bool| Recursion::MatchNotStructural {
            of: of_f(),
            call: call("f a (g n)", Some("f")),
            of_a_sibling: false,
            places: vec![
                Column {
                    place: column(1),
                    does: Descent::Repeats,
                    barred_by: None,
                },
                Column {
                    place: column(2),
                    does: Descent::Neither,
                    barred_by: None,
                },
            ],
            passed,
            bound_by_a_local_elim,
            has_no_argument: false,
            path_constructor: None,
            parted: None,
        };
    let of_a_sibling = |bound_by_a_local_elim: bool| Recursion::MatchNotStructural {
        of: of_f(),
        call: call("g (suc n)", Some("g")),
        of_a_sibling: true,
        places: vec![Column {
            place: column(2),
            does: Descent::Neither,
            barred_by: None,
        }],
        passed: Vec::new(),
        bound_by_a_local_elim,
        has_no_argument: false,
        path_constructor: None,
        parted: None,
    };
    let smaller = |barred_by: Option<Box<Call>>| Recursion::MatchNotStructural {
        of: of_f(),
        call: call("f (g a) n", Some("f")),
        of_a_sibling: false,
        places: vec![Column {
            place: column(2),
            does: Descent::Descends,
            barred_by,
        }],
        passed: Vec::new(),
        bound_by_a_local_elim: false,
        has_no_argument: false,
        path_constructor: None,
        parted: None,
    };
    let across = |from: u32, from_barred: Option<Bar>, to: u32, to_barred: Option<Bar>| Across {
        from,
        from_barred,
        to,
        to_barred,
    };
    let pulls = |written: &str, callee: &str, descends: Vec<Across>| Pulls {
        call: *call(written, Some(callee)),
        caller: declared("f"),
        of_a_sibling: callee != "f",
        descends,
        parted: None,
    };
    let no_choice =
        |calls: Vec<Pulls>| Recursion::MatchNoChoiceOfArgumentsServesTheCalls { of: of_f(), calls };
    let first_match_alone = |in_every_clause: bool| Bar::NoBelow {
        closed_by: ClosedBy::Index,
        in_every_clause,
    };
    let differs = |callee: Option<&str>, blank: bool, at_a_pretype: bool| {
        Recursion::MatchCallChangesAnArgumentThatTheRecursionKeeps {
            of: of_f(),
            call: call("f (suc a) n", callee),
            argument: 1,
            within: Vec::new(),
            compared: s.demanded(),
            blank,
            left_out: false,
            at_a_pretype,
            by_an_outer_recursion: false,
        }
    };
    let differs_inside =
        |written: &str, step: PatStep| Recursion::MatchCallChangesAnArgumentThatTheRecursionKeeps {
            of: of_f(),
            call: call(written, Some("f")),
            argument: 1,
            within: vec![step],
            compared: s.demanded(),
            blank: true,
            left_out: false,
            at_a_pretype: false,
            by_an_outer_recursion: false,
        };
    let equation_fails =
        |of: Box<Of>, call: Box<Call>, repeats_at: Vec<u32>| Recursion::MatchEquationOfACallFails {
            of,
            call,
            index: 1,
            type_at: None,
            compared: s.either_way(),
            repeats_at,
        };
    vec![
        sample(
            "nothing was passed over",
            Bears,
            not_structural(Vec::new(), false),
        ),
        sample(
            "the variable is an elim expression's",
            Bears,
            not_structural(Vec::new(), true),
        ),
        sample(
            "the name stands alone",
            Bears,
            Recursion::MatchNotStructural {
                of: of_f(),
                call: call("f", Some("f")),
                of_a_sibling: false,
                places: Vec::new(),
                passed: Vec::new(),
                bound_by_a_local_elim: false,
                has_no_argument: true,
                path_constructor: None,
                parted: None,
            },
        ),
        sample(
            "it gets smaller where another call does not",
            Bears,
            smaller(Some(call("f a (g n)", Some("f")))),
        ),
        sample(
            "it gets smaller, and no call was found in the way",
            Bears,
            smaller(None),
        ),
        sample(
            "two were passed over, each for its reason",
            Bears,
            not_structural(
                vec![
                    Passed {
                        candidate: s.entry("y"),
                        why: PassedWhy::NoHeadForm,
                    },
                    Passed {
                        candidate: s.entry("z"),
                        why: PassedWhy::NoBelow {
                            closed_by: ClosedBy::Index,
                        },
                    },
                ],
                false,
            ),
        ),
        sample(
            "a call of another function of the block",
            Bears,
            of_a_sibling(false),
        ),
        sample(
            "a call of another function of the block; the variable is an elim expression's",
            Bears,
            of_a_sibling(true),
        ),
        sample(
            "a call of a function that never calls back",
            Bears,
            no_choice(vec![Pulls {
                parted: Some(Box::new(Cut {
                    first: vec![declared("g")],
                    then: vec![declared("f")],
                })),
                ..pulls("g n zero", "g", Vec::new())
            }]),
        ),
        sample(
            "one call: the function that is called writes no constructor where it gets smaller",
            Bears,
            no_choice(vec![pulls(
                "g n zero",
                "g",
                vec![across(2, None, 1, Some(Bar::NoConstructor))],
            )]),
        ),
        sample(
            "one call: its own function cannot recurse where it gets smaller: a variable in some clause",
            Bears,
            no_choice(vec![pulls(
                "g n",
                "g",
                vec![across(2, Some(first_match_alone(false)), 1, None)],
            )]),
        ),
        sample(
            "one call of the function itself, at two arguments: no data type; another is matched first",
            Bears,
            no_choice(vec![pulls(
                "f a n",
                "f",
                vec![
                    across(1, Some(Bar::NoDataType), 1, Some(Bar::NoDataType)),
                    across(
                        2,
                        Some(first_match_alone(true)),
                        2,
                        Some(first_match_alone(true)),
                    ),
                ],
            )]),
        ),
        sample(
            "three calls: of the function itself, at either of two arguments; of another, by either of two pairs; one that gets smaller only where something bars it",
            Bears,
            no_choice(vec![
                pulls(
                    "f a n",
                    "f",
                    vec![across(1, None, 1, None), across(2, None, 2, None)],
                ),
                pulls(
                    "g a n",
                    "g",
                    vec![across(1, None, 1, None), across(2, None, 2, None)],
                ),
                pulls(
                    "f (suc a) n",
                    "f",
                    vec![across(2, Some(Bar::NoDataType), 2, Some(Bar::NoDataType))],
                ),
            ]),
        ),
        sample(
            "",
            Bears,
            Recursion::MatchHypothesisWhereNoMotiveIsWritten {
                of: of_an_elim(),
                named: Box::new(name("h")),
                field: s.boxed("f"),
            },
        ),
        sample(
            "closed by a mutual block",
            Bears,
            Recursion::MatchCallTooDeepForItsType {
                of: of_f(),
                call: call("f a m", Some("f")),
                pattern: place(),
                depth: 2,
                data_type: Box::new(declared("Tr")),
                closed_by: ClosedBy::Mutual,
            },
        ),
        sample(
            "closed by a path constructor",
            Bears,
            Recursion::MatchCallTooDeepForItsType {
                of: of_f(),
                call: call("f a m", Some("f")),
                pattern: place(),
                depth: 3,
                data_type: Box::new(declared("S¹")),
                closed_by: ClosedBy::PathConstructor,
            },
        ),
        sample(
            "it hangs on another entry of the reach",
            Bears,
            parameters(by_a_call(), Some("b")),
        ),
        sample(
            "it hangs on the first of the reach, which an index names",
            Bears,
            parameters(by_an_index(), Some("a")),
        ),
        sample(
            "it hangs on the first of the reach, which a call changes",
            Bears,
            parameters(by_a_call(), Some("a")),
        ),
        sample(
            "it hangs on the first of the reach, in a block of functions",
            Bears,
            parameters(Box::new(ReachStart::Block), Some("a")),
        ),
        sample(
            "what it hangs on has not been sought",
            Bears,
            parameters(by_a_call(), None),
        ),
        sample(
            "the call writes another text at a type with one element",
            Bears,
            parameters(by_a_call_at_one_element(), Some("b")),
