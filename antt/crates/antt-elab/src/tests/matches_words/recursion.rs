





                            closed_by: ClosedBy::Index,
                        "put `c …` where its data type is known".into(),
                        2,
                        2,
                        candidate: s.entry("y"),
                        candidate: s.entry("z"),
                        Outstanding::WhatDecidesAMetavariable,
                        Some(first_match_alone(true)),
                        Some(first_match_alone(true)),
                        why: PassedWhy::NoBelow {
                        why: PassedWhy::NoHeadForm,
                        },
                    "f (suc a) n",
                    "f a n",
                    "f",
                    "f",
                    "g a n",
                    "g",
                    ),
                    ),
                    a_part: false,
                    across(
                    across(1, Some(Bar::NoDataType), 1, Some(Bar::NoDataType)),
                    barred_by: None,
                    barred_by: None,
                    constructor: declared("mk"),
                    decided_by: NotYet::of(
                    does: Descent::Neither,
                    does: Descent::Repeats,
                    field: 1,
                    first: vec![declared("g")],
                    index: 1,
                    index: 2,
                    of: Origin::Blank,
                    Passed {
                    Passed {
                    path: Vec::new(),
                    path: Vec::new(),
                    place: column(1),
                    place: column(2),
                    reason: Reason(Vec::new()),
                    shown_as: MetaName::shown_as("?ℓ0".to_string()),
                    then: vec![declared("f")],
                    ty: s.t("T b"),
                    vec![across(1, None, 1, None), across(2, None, 2, None)],
                    vec![across(1, None, 1, None), across(2, None, 2, None)],
                    vec![across(2, Some(Bar::NoDataType), 2, Some(Bar::NoDataType))],
                    written: WrittenAs::Named { name: name("k") },
                    },
                    },
                "f (mk v) n",
                "f a n",
                "f",
                "g n zero",
                "g n",
                "g",
                "g",
                "replace that `_` with the term it stands for".into(),
                ),
                ),
                ),
                ..pulls("g n zero", "g", Vec::new())
                ],
                ],
                a_variable_at: None,
                a_variable_at: Some(Box::new(s.t("T b"))),
                argument: 1,
                argument: 1,
                argument: 1,
                asked: asked(Rule::Heads, Premise::ValueHead),
                asked: asked(Rule::LocalElim, Premise::GoalHead),
                asked: asked(Rule::LocalElim, Premise::TypeHead),
                asked: asked(Rule::LocalElim, Premise::TypeHead),
                asked: asked(Rule::LocalElim, Premise::TypeHead),
                asked: asked(Rule::LocalElim, Premise::TypeHead),
                asked: asked(Rule::Split, Premise::TypeHead),
                at_a_pretype: false,
                blank: false,
                bound_by_a_local_elim: false,
                by_an_outer_recursion: true,
                call: call("f (suc a) n", Some("f")),
                call: call("f _ n", Some("f")),
                call: call("f a m", Some("f")),
                call: call("f a m", Some("f")),
                call: call("f a n", Some("f")),
                call: call("f a n", Some("f")),
                call: call("f zero n", Some("f")),
                call: call("f", Some("f")),
                call: call("h", None),
                closed_by: ClosedBy::Mutual,
                closed_by: ClosedBy::PathConstructor,
                Column {
                Column {
                compared: s.demanded(),
                compared: s.demanded(),
                data_type: Box::new(declared("S¹")),
                data_type: Box::new(declared("Tr")),
                depth: 2,
                depth: 3,
                entry: Box::new(s.standing("a", 1, true, false)),
                entry: s.boxed("a"),
                entry: s.boxed("i"),
                entry: s.boxed("y"),
                entry: s.boxed("y"),
                entry: s.boxed("φ"),
                false,
                field: s.boxed("f"),
                field: s.valued("m", "T b"),
                generalizes_from: s.boxed("a"),
                generalizes_from: s.boxed("a"),
                generalizes_from: s.boxed("a"),
                generalizes_from: s.boxed("a"),
                generalizes_from: s.boxed("i"),
                generalizes_from: s.boxed("φ"),
                has_no_argument: true,
                head: HeadKind::Data,
                holds: s.valued("k x", "ℕ"),
                holds: s.valued("n", "ℕ"),
                in_an_elim: None,
                in_an_elim: None,
                in_an_elim: None,
                in_an_elim: Some(Box::new(cannot_infer::LooksInto::TheExpectedType)),
                in_an_elim: Some(Box::new(cannot_infer::LooksInto::TheTypeOfAnArgument {
                in_an_elim: Some(Box::new(cannot_infer::LooksInto::TheTypeOfWhatIsMatched)),
                in_an_elim: Some(Box::new(cannot_infer::LooksInto::WhatIsOpen)),
                index: 1,
                index: 1,
                introduced_at: place(),
                left_out: false,
                level: None,
                level: None,
                level: None,
                level: None,
                level: None,
                level: None,
                level: Some(Box::new(cannot_infer::WaitedForALevel {
                named: Box::new(name("h")),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of_a_sibling: false,
                open: None,
                open: None,
                open: Some(Box::new(a_blank_is_waited_for())),
                open: Some(Box::new(a_blank_is_waited_for())),
                open: Some(Box::new(a_blank_is_waited_for())),
                open: Some(Box::new(a_blank_is_waited_for())),
                open: Some(Box::new(a_blank_is_waited_for())),
                Outstanding::WhatDecidesAMetavariable,
                parted: None,
                parted: Some(Box::new(Cut {
                passed: Vec::new(),
                path: Vec::new(),
                path_constructor: None,
                PatStep::Con {
                pattern: place(),
                pattern: place(),
                place: Box::new(column(1)),
                place: Box::new(TargetPlace {
                place: Box::new(TargetPlace {
                places: Vec::new(),
                pulls(
                pulls(
                pulls(
                reason: Reason(Vec::new()),
                recursed_on: Box::new(s.standing("x", 2, true, false)),
                recursed_on: s.boxed("l"),
                recursed_on: s.boxed("l"),
                recursed_on: s.boxed("l"),
                recursed_on: s.boxed("l"),
                recursed_on: s.boxed("l"),
                recursed_on: s.boxed("x"),
                recursed_on: s.boxed("x"),
                repeats_at: Vec::new(),
                shown_as: MetaName::shown_as("?0".to_string()),
                stands_for: StandsFor {
                starts_there_for: Box::new(ReachStart::Block),
                starts_there_for: by_a_call(),
                starts_there_for: by_a_call(),
                starts_there_for: by_a_call(),
                starts_there_for: by_a_call_at_one_element(),
                starts_there_for: by_an_index(),
                type_at: Some(Box::new(column(1))),
                value: s.valued("a", "ℕ"),
                value: s.valued("zero", "ℕ"),
                values: vec![*s.valued("g a", "ℕ")],
                values: vec![*s.valued("g a", "ℕ")],
                values: vec![*s.valued("g a", "ℕ")],
                values: vec![*s.valued("g a", "ℕ")],
                values: vec![*s.valued("g a", "ℕ")],
                values: vec![*s.valued("g a", "ℕ")],
                values: Vec::new(),
                vec![
                vec![
                vec![across(2, None, 1, Some(Bar::NoConstructor))],
                vec![across(2, Some(first_match_alone(false)), 1, None)],
                wanted: Box::new(declared("suc")),
                wanted: s.t("Fin (suc n)"),
                within: Vec::new(),
                })),
                })),
                })),
                }),
                }),
                },
                },
                },
                },
            "",
            "",
            "",
            "",
            "",
            "",
            "a call in a tactic's list",
            "a call of a function that never calls back",
            "a call of another function of the block",
            "a call of another function of the block; the variable is an elim expression's",
            "a call of another member of the block: the number alone",
            "a call of the function itself: the argument is named",
            "a call, with arguments to write out",
            "a call, with none",
            "a hypothesis's name in an elim expression",
            "a level's metavariable",
            "a variable at a pretype",
            "an `elim` on what has a type that is itself what is open",
            "an `elim` with no scrutinee, at a type that is itself what is open",
            "an `elim`: something else that is stuck on what is open",
            "an `elim`: the type of an argument of the form's own function",
            "an outer recursion keeps the argument",
            "another entry than the first",
            "closed by a mutual block",
            "closed by a path constructor",
            "in a block of functions, on an argument that no clause names",
            "it gets smaller where another call does not",
            "it gets smaller, and no call was found in the way",
            "it hangs on another entry of the reach",
            "it hangs on the first of the reach, in a block of functions",
            "it hangs on the first of the reach, which a call changes",
            "it hangs on the first of the reach, which an index names",
            "neither is",
            "nothing was passed over",
            "one call of the function itself, at two arguments: no data type; another is matched first",
            "one call: its own function cannot recurse where it gets smaller: a variable in some clause",
            "one call: the function that is called writes no constructor where it gets smaller",
            "the argument stands at a pretype",
            "the call changes the entry itself",
            "the call has a blank in a tuple",
            "the call leaves out an argument at a pretype",
            "the call leaves out an implicit field",
            "the call leaves the argument unwritten",
            "the call writes another text at a type with one element",
            "the call writes another text at a type with one element",
            "the first of the reach itself",
            "the metavariable and the value are known",
            "the name stands alone",
            "the same, where the clause does not name it",
            "the type of an argument",
            "the variable is an elim expression's",
            "three calls: of the function itself, at either of two arguments; of another, by either of two pairs; one that gets smaller only where something bars it",
            "two were passed over, each for its reason",
            "what it hangs on has not been sought",
            ),
            ),
            ),
            )]),
            )]),
            )]),
            ]),
            ],
            argument: 1,
            argument: 1,
            at_a_pretype,
            at_a_pretype: false,
            barred_by,
            barred_by: None,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            blank,
            blank: true,
            bound_by_a_local_elim,
            by_an_outer_recursion: false,
            by_an_outer_recursion: false,
            call,
            call: *call("f (record {}) n", Some("f")),
            call: *call("f (suc a) n", Some("f")),
            call: call("f (suc a) n", callee),
            call: call("f a (g n)", Some("f")),
            call: call(written, Some("f")),
            cannot_infer::Finding::MatchBlankOfAHypothesisUndecided {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNeedsWhatIsStillOpen {
            cannot_infer::Finding::MatchNoExpectedType { of: of_an_elim() },
            compared: s.demanded(),
            compared: s.demanded(),
            compared: s.either_way(),
            decided_by: NotYet::of(
            differs(Some("f"), false, false),
            differs(Some("f"), false, true),
            differs(Some("f"), true, false),
            differs(Some("f"), true, true),
            differs(Some("g"), false, false),
            differs_inside(
            differs_inside("f (_ , v) n", PatStep::Tuple { component: 1 }),
            does: Descent::Descends,
            does: Descent::Neither,
            equation_fails(of_an_elim(), call("h", None), Vec::new()),
            equation_fails(of_f(), call("f a n", Some("f")), vec![1, 2]),
            equation_fails(of_f(), call("f a n", Some("f")), Vec::new()),
            expected_record::Finding::MatchArgumentOfACallIsAtNoRecordType {
            generalizes_from: s.boxed("a"),
            has_no_argument: false,
            index: 1,
            left_out: false,
            left_out: false,
            MayNotBear,
            no_choice(vec![
            no_choice(vec![Pulls {
            no_choice(vec![pulls(
            no_choice(vec![pulls(
            no_choice(vec![pulls(
            NoAdvice,
            NoAdvice,
            not_before: s.not_before("a", first),
            not_structural(
            not_structural(Vec::new(), false),
            not_structural(Vec::new(), true),
            of,
            of: of_f(),
            of: of_f(),
            of: of_f(),
            of: of_f(),
            of_a_sibling(false),
            of_a_sibling(true),
            of_a_sibling: false,
            one_element: false,
            one_element: true,
            parameter: 1,
            parameters(Box::new(ReachStart::Block), Some("a")),
            parameters(by_a_call(), None),
            parameters(by_a_call(), Some("a")),
            parameters(by_a_call(), Some("b")),
            parameters(by_a_call_at_one_element(), Some("b")),
            parameters(by_an_index(), Some("a")),
            parted: None,
            passed,
            path_constructor: None,
            place: column(1),
            place: column(1),
            place: column(2),
            place: column(2),
            place: TargetPlace {
            places: vec![
            recursed_on: s.boxed("x"),
            Recursion::MatchCallChangesAnArgumentThatTheRecursionKeeps {
            Recursion::MatchCallLacksTheConstructorOfThePattern {
            Recursion::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps {
            Recursion::MatchCallTooDeepForItsType {
            Recursion::MatchCallTooDeepForItsType {
            Recursion::MatchEquationOfACallFails {
            Recursion::MatchHypothesisWhereNoMotiveIsWritten {
            Recursion::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
            Recursion::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
            Recursion::MatchNotStructural {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Recursion::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            repeats_at,
            smaller(None),
            smaller(Some(call("f a (g n)", Some("f")))),
            starts_there_for: starts,
            type_at: None,
            waits_for: None,
            which: Open {
            within: vec![step],
            within: Vec::new(),
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            }]),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        argument: column,
        bound_by_a_local_elim,
        bound_by_a_local_elim: false,
        Box::new(ReachStart::Call {
        Box::new(ReachStart::Call {
        Box::new(ReachStart::Index {
        call: *call(written, Some(callee)),
        call: call("f (g a) n", Some("f")),
        call: call("g (suc n)", Some("g")),
        caller: declared("f"),
        closed_by: ClosedBy::Index,
        descends,
        from,
        from_barred,
        has_no_argument: false,
        has_no_argument: false,
        in_every_clause,
        of: of_f(),
        of: of_f(),
        of_a_sibling: callee != "f",
        of_a_sibling: false,
        of_a_sibling: true,
        parted: None,
        parted: None,
        parted: None,
        passed: Vec::new(),
        passed: Vec::new(),
        path: Vec::new(),
        path_constructor: None,
        path_constructor: None,
        places: vec![Column {
        places: vec![Column {
        reason: Reason(Vec::new()),
        Recursion::MatchCallChangesAnArgumentThatTheRecursionKeeps {
        Recursion::MatchParameterDependsOnWhatTheRecursionGeneralizes {
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        to,
        to_barred,
        undetermined: Undetermined {
        |calls: Vec<Pulls>| Recursion::MatchNoChoiceOfArgumentsServesTheCalls { of: of_f(), calls };
        |of: Box<Of>, call: Box<Call>, repeats_at: Vec<u32>| Recursion::MatchEquationOfACallFails {
        |passed: Vec<Passed>, bound_by_a_local_elim: bool| Recursion::MatchNotStructural {
        |written: &str, step: PatStep| Recursion::MatchCallChangesAnArgumentThatTheRecursionKeeps {
        }
        }
        })
        })
        })
        },
        };
        };
        };
        }],
        }],
    ]
    Across, Bar, Call, ClosedBy, Column, Cut, Descent, HeadKind, Of, Passed, PassedWhy, PatPlace,
    cannot_infer::WaitedFor {
    held_to_the_form(samples(&Terms::harvested()));
    let across = |from: u32, from_barred: Option<Bar>, to: u32, to_barred: Option<Bar>| Across {
    let by_a_call = || {
    let by_a_call_at_one_element = || {
    let by_an_index = || {
    let column = |column: u32| PatPlace {
    let differs = |callee: Option<&str>, blank: bool, at_a_pretype: bool| {
    let differs_inside =
    let equation_fails =
    let first_match_alone = |in_every_clause: bool| Bar::NoBelow {
    let no_choice =
    let not_structural =
    let of_a_sibling = |bound_by_a_local_elim: bool| Recursion::MatchNotStructural {
    let parameters = |starts: Box<ReachStart>, first: Option<&str>| {
    let pulls = |written: &str, callee: &str, descends: Vec<Across>| Pulls {
    let smaller = |barred_by: Option<Box<Call>>| Recursion::MatchNotStructural {
    PatStep, Premise, Pulls, ReachStart, Rule, TargetPlace, WrittenAs,
    pinned("recursion", samples(&Terms::harvested()));
    use Advice::{Bears, MayNotBear, None as NoAdvice};
    vec![
    }
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Recursion, and what a match waits for (sections 11, 12, 13 and 16): samples of their refusals.
/// A written `_` that a match waits for.
fn a_blank_is_waited_for() -> cannot_infer::WaitedFor {
fn each_says_what_to_write_and_says_it_first() {
fn the_words_are_the_goldens() {
pub(super) fn samples(s: &Terms) -> Vec<Sample> {
use crate::matter::clauses::{Open, Undetermined};
use crate::matter::matches::{
use crate::matter::not_structural::Finding as Recursion;
use crate::matter::reason::{Origin, Reason, StandsFor};
use crate::matter::{MetaName, NotYet, Outstanding, cannot_infer, expected_record};
use super::{Advice, Sample, Terms, asked, call, declared, name, of_an_elim, of_f, place, sample};
use super::{held_to_the_form, pinned};
}
}
}
}
};
