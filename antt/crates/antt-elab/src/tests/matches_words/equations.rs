





                                argument: 1,
                                argument: 1,
                                named_in_the_text: false,
                                named_in_the_text: false,
                                part_of: Some(name("env")),
                                part_of: Some(name("env")),
                                whole: false,
                                whole: false,
                            ..s.entry("env.constants")
                            ..s.entry("env.constants")
                            definition: declared("g"),
                            definition: declared("g"),
                            definition: declared("g"),
                            entry: s.standing("n₂", 3, true, true),
                            s.standing("n₁", 1, true, true),
                            s.standing("n₂", 3, true, true)
                            stands: Some(Stands {
                            stands: Some(Stands {
                            typed_over_before: true,
                            variable: name("g"),
                            }),
                            }),
                        )
                        ..*s.not_before_of(
                        a_trial_unfolds_it: false,
                        a_trial_unfolds_it: true,
                        at: HeadKind::DeclaredRecord,
                        at: HeadKind::Record,
                        by: MayComputeBy::ADefinitionWithHoles {
                        by: MayComputeBy::AnOuterVariable {
                        by: MayComputeBy::ASealedDefinition {
                        by: MayComputeBy::ASealedDefinition {
                        by: MayComputeBy::SomethingElse,
                        constructor: Box::new(declared("loop"))
                        constructor: Box::new(declared("loop"))
                        definition: declared("g"),
                        definition: declared("g"),
                        Entry {
                        Entry {
                        hangs_on: Some(HangsOn {
                        of: reason::Waits::AValue,
                        of: reason::Waits::AValue,
                        remedy: reason::Remedy::ALemma,
                        remedy: reason::Remedy::Unfold { in_a_body: true },
                        s.standing("k", 2, true, true)
                        s.standing("k", 2, true, true)
                        s.standing("n₁", 1, true, true),
                        s.standing("n₂", 3, true, true)
                        s.standing("q", 1, false, true)
                        s.standing("w", 2, true, true),
                        s.standing("x", 1, true, false),
                        s.standing("z", 2, false, true)
                        term: s.t("g a"),
                        term: s.t("g a"),
                        term: s.t("g a"),
                        term: s.t("g a"),
                        term: s.t("g a"),
                        variable: *s.boxed("a"),
                        variable: *s.boxed("a"),
                        }),
                        },
                        },
                        },
                        },
                        },
                        },
                    )
                    )
                    )
                    )
                    )
                    at_a_record_type: false,
                    at_a_record_type: false,
                    at_a_record_type: false,
                    at_a_record_type: true,
                    at_a_record_type: true,
                    could_be: s.boxed("m"),
                    could_be: s.boxed("n"),
                    could_be: s.boxed("n"),
                    could_be: s.boxed("n"),
                    could_be: s.boxed("n"),
                    could_be: s.boxed("n"),
                    cube: CubeOrigin::Constructor {
                    cube: CubeOrigin::Constructor {
                    entry: s.boxed("v"),
                    entry: s.boxed("v"),
                    entry: s.boxed("y"),
                    entry: s.boxed("y"),
                    entry: s.boxed("y"),
                    movable: vec![s.entry("z")],
                    movable: vec![s.entry("z")],
                    not_before: Box::new(NotBefore {
                    not_before: s.not_before("m", None),
                    not_before: s.not_before("m", Some("z")),
                    not_before: s.not_before("m", Some("z")),
                    not_before: s.not_before("m", Some("z")),
                    not_before: s.not_before("n", Some("n"))
                    not_before: s.not_before("n", Some("n"))
                    not_before: s.not_before("n", Some("n"))
                    not_before: s.not_before("n", Some("p"))
                    not_before: s.not_before("n", Some("z"))
                    not_before: s.not_before("n₁", None)
                    not_before: s.not_before("n₁", Some("n₂"))
                    not_before: s.not_before("p", None),
                    not_before: s.not_before("p", None),
                    not_before: s.not_before("p", Some("z")),
                    not_before: s.not_before_of(
                    not_before: s.not_before_of(
                    not_before: s.not_before_of(
                    not_before: s.not_before_of(
                    not_before: s.not_before_of(
                    not_before: s.not_before_of(s.entry("m"), s.standing("z", 2, false, true)),
                    part: None,
                    part: Some(Box::new(FreePart {
                    part: Some(Box::new(FreePart {
                    part: Some(Box::new(FreePart {
                    part: Some(Box::new(FreePart {
                    part: Some(Box::new(FreePart {
                    passed_over: vec![name("env")],
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    passed_over: Vec::new(),
                    reason: Reason(vec![reason::Clause::WaitsOn {
                    reason: Reason(vec![reason::Clause::WaitsOn {
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    side: Side::Scrutinee,
                    side: Side::Target,
                    side: Side::Target,
                    side: Side::Target,
                    side: Side::Target,
                    side: Side::Target,
                    solved_whole: vec![SolvedWhole {
                    solved_whole: vec![SolvedWhole {
                    solved_whole: Vec::new(),
                    solved_whole: Vec::new(),
                    solved_whole: Vec::new(),
                    waits_on("g", reason::Remedy::Unfold { in_a_body: true }),
                    waits_on("h", reason::Remedy::ALemma),
                    })
                    })),
                    })),
                    })),
                    })),
                    })),
                    },
                    },
                    }]),
                    }]),
                    }],
                    }],
                ],
                entry: s.boxed("y"),
                entry: s.boxed("y"),
                entry: s.boxed("y"),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                MatchEquationSolvesAcrossADimensionWithFaces {
                MatchEquationSolvesAcrossADimensionWithFaces {
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                near: what_is_near,
                None,
                not_before: s.not_before("a", None),
                not_before: s.not_before("a", Some("a")),
                not_before: s.not_before("a", Some("n")),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                of_f(),
                reason: Reason(reason),
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                s,
                scrutinee_head: ValueKind::Other,
                Some(s.boxed("n")),
                Some(s.boxed("n")),
                target_head: ValueKind::Con,
                ty_head: HeadKind::Data,
                vec![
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
                }
                }
                }
                }
            "",
            "",
            "a crossing of two declared arguments, in the text's order",
            "a crossing of two declared arguments, the later typed over the earlier",
            "a crossing",
            "a crossing: and that variable is an implicit argument that no clause binds",
            "a crossing: the earlier is a component of a variable that the equations opened",
            "a crossing: the later is a field of a pattern, the earlier an argument that no clause names",
            "a crossing: the match binds them against the text's order",
            "a crossing: what it hangs on has not been sought",
            "a part is stuck on a definition with holes",
            "a part is stuck on a sealed definition that this module may not unfold",
            "a part is stuck on a sealed definition",
            "a part of the side can change",
            "an earlier equation has solved a variable at a record type whole",
            "at a record type",
            "every part is a component of the variable already",
            "it hangs on a field of a pattern, which is declared nowhere",
            "it hangs on a later argument",
            "it hangs on the solved variable itself",
            "it has not been sought",
            "its type names a later argument",
            "its type names a later argument",
            "its type names what is matched on",
            "near: a cycle at no live variable",
            "near: the same constructor of an indexed family",
            "near: the sides are one",
            "near: the sides convert",
            "near: two constructors of a type with path constructors",
            "nothing near, in an elim expression",
            "on the variable itself",
            "something can be moved",
            "something can be moved, at a record type",
            "the other side depends on the variable itself",
            "the sides are stuck on definitions that do not unfold, of which this module may unfold one",
            "the two sides are one",
            "the variable that was solved whole stands at a declared record, where no tuple pattern can be written",
            "what it hangs on is known",
            "what its type names has not been sought",
            "why a part may compute further is not seen at its head",
            $($field: $value),*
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
            arose: Arose::Case,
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
            chosen: $chosen,
            constructor: Some(Box::new(declared("c"))),
            equation: $s.equation(),
            MatchNoStepSolvesTheEquation {
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            MayNotBear,
            no_step(of_an_elim(), None),
            no_step(of_f(), Some(Near::CycleAtNoLiveVariable)),
            no_step(of_f(), Some(Near::HeadsAtAnIndexedFamily)),
            no_step(of_f(), Some(Near::HeadsAtPathConstructors)),
            no_step(of_f(), Some(Near::SidesAreOne)),
            no_step(of_f(), Some(Near::SidesConvert)),
            of,
            of: $of,
            s,
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(
            stuck!(s, of_f(), MatchEquationSidesAreTheSame {}),
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
            stuck_on(
            }
            },
            },
            },
        )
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
        a_trial_unfolds_it: matches!(remedy, reason::Remedy::Unfold { .. }),
        definition: declared(definition),
        of: reason::Waits::AValue,
        remedy,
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
        sample("nothing near, by clauses", Bears, no_step(of_f(), None)),
        stuck!(
        stuck!($s, $of, None, $variant { $($field: $value),* })
        Stuck::$variant {
        }
    ($s:expr, $of:expr, $chosen:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
    ($s:expr, $of:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
    ]
    Arose, CubeOrigin, Entry, FreePart, HangsOn, HeadKind, MayComputeBy, Near, NotBefore, Of, Side,
    held_to_the_form(samples(&Terms::harvested()));
    let no_step = |of: Box<Of>, near: Option<Near>| stuck_on(of, near, Vec::new());
    let stuck_on = |of: Box<Of>, what_is_near: Option<Near>, reason: Vec<reason::Clause>| {
    let waits_on = |definition: &str, remedy: reason::Remedy| reason::Clause::WaitsOn {
    pinned("equations", samples(&Terms::harvested()));
    SolvedWhole, Stands, ValueKind,
    use Advice::{Bears, MayNotBear};
    vec![
    };
    };
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The index equations (sections 6, 7 and 15): samples of their refusals.
/// A finding of a stuck equation: the six fields that all have, then its own.
fn each_says_what_to_write_and_says_it_first() {
fn the_words_are_the_goldens() {
macro_rules! stuck {
pub(super) fn samples(s: &Terms) -> Vec<Sample> {
use crate::matter::index_equation_not_solved::Finding as Stuck;
use crate::matter::matches::{
use crate::matter::reason::{self, Reason};
use super::{Advice, Sample, Terms, declared, name, of_an_elim, of_f, sample};
use super::{held_to_the_form, pinned};
}
}
}
}
};
