// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The index equations (sections 6, 7 and 15): samples of their refusals.

use super::{Advice, Sample, Terms, declared, name, of_an_elim, of_f, sample};
use super::{held_to_the_form, pinned};
use crate::matter::index_equation_not_solved::Finding as Stuck;
use crate::matter::matches::{
    Arose, CubeOrigin, Entry, FreePart, HangsOn, HeadKind, MayComputeBy, Near, NotBefore, Of, Side,
    SolvedWhole, Stands, ValueKind,
};
use crate::matter::reason::{self, Reason};

/// A finding of a stuck equation: the six fields that all have, then its own.
macro_rules! stuck {
    ($s:expr, $of:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
        stuck!($s, $of, None, $variant { $($field: $value),* })
    };
    ($s:expr, $of:expr, $chosen:expr, $variant:ident { $($field:ident : $value:expr),* $(,)? }) => {
        Stuck::$variant {
            of: $of,
            equation: $s.equation(),
            constructor: Some(Box::new(declared("c"))),
            arose: Arose::Case,
            chosen: $chosen,
            $($field: $value),*
        }
    };
}

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::{Bears, MayNotBear};
    let stuck_on = |of: Box<Of>, what_is_near: Option<Near>, reason: Vec<reason::Clause>| {
        stuck!(
            s,
            of,
            MatchNoStepSolvesTheEquation {
                ty_head: HeadKind::Data,
                target_head: ValueKind::Con,
                scrutinee_head: ValueKind::Other,
                near: what_is_near,
                reason: Reason(reason),
            }
        )
    };
    let no_step = |of: Box<Of>, near: Option<Near>| stuck_on(of, near, Vec::new());
    let waits_on = |definition: &str, remedy: reason::Remedy| reason::Clause::WaitsOn {
        of: reason::Waits::AValue,
        definition: declared(definition),
        a_trial_unfolds_it: matches!(remedy, reason::Remedy::Unfold { .. }),
        remedy,
    };
    vec![
        sample(
            "what its type names has not been sought",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", None),
            },
        ),
        sample(
            "its type names a later argument",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", Some("n")),
            },
        ),
        sample(
            "its type names what is matched on",
            Bears,
            Stuck::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of: of_f(),
                entry: s.boxed("y"),
                not_before: s.not_before("a", Some("a")),
            },
        ),
        sample(
            "",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", None),
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "its type names a later argument",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", Some("z")),
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "at a record type",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                    entry: s.boxed("y"),
                    not_before: s.not_before("p", None),
                    at_a_record_type: true,
                }
            ),
        ),
        sample(
            "what it hangs on is known",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "it hangs on a field of a pattern, which is declared nowhere",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before_of(s.entry("m"), s.standing("z", 2, false, true)),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "an earlier equation has solved a variable at a record type whole",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: vec![SolvedWhole {
                        variable: *s.boxed("a"),
                        at: HeadKind::Record,
                    }],
                }
            ),
        ),
        sample(
            "the variable that was solved whole stands at a declared record, where no tuple pattern can be written",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", Some("z")),
                    solved_whole: vec![SolvedWhole {
                        variable: *s.boxed("a"),
                        at: HeadKind::DeclaredRecord,
                    }],
                }
            ),
        ),
        sample(
            "it has not been sought",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    not_before: s.not_before("m", None),
                    solved_whole: Vec::new(),
                }
            ),
        ),
        sample(
            "the two sides are one",
            Bears,
            stuck!(s, of_f(), MatchEquationSidesAreTheSame {}),
        ),
        sample(
            "it hangs on a later argument",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                    entry: s.boxed("v"),
                    not_before: s.not_before("n", Some("p"))
                }
            ),
        ),
        sample(
            "it hangs on the solved variable itself",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                    entry: s.boxed("v"),
                    not_before: s.not_before("n", Some("n"))
                }
            ),
        ),
        sample(
            "something can be moved",
            Bears,
            stuck!(
                s,
                of_f(),
                Some(s.boxed("n")),
                MatchEquationSolvesAcrossADimensionWithFaces {
                    cube: CubeOrigin::Constructor {
                        constructor: Box::new(declared("loop"))
                    },
                    movable: vec![s.entry("z")],
                    at_a_record_type: false,
                }
            ),
        ),
        sample(
            "something can be moved, at a record type",
            Bears,
            stuck!(
                s,
                of_f(),
                Some(s.boxed("n")),
                MatchEquationSolvesAcrossADimensionWithFaces {
                    cube: CubeOrigin::Constructor {
                        constructor: Box::new(declared("loop"))
                    },
                    movable: vec![s.entry("z")],
                    at_a_record_type: true,
                }
            ),
        ),
        sample(
            "",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                    not_before: s.not_before("n", Some("z"))
                }
            ),
        ),
        sample(
            "on the variable itself",
            MayNotBear,
            stuck!(
                s,
                of_f(),
                MatchTypeOfAnEquationDependsOnWhatItSolves {
                    not_before: s.not_before("n", Some("n"))
                }
            ),
        ),
        sample(
            "a crossing",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before("n₁", Some("n₂"))
                }
            ),
        ),
        sample(
            "a crossing of two declared arguments, in the text's order",
            Bears,
            stuck!(
                s,
                of_f(),
                MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    passed_over: Vec::new(),
                    not_before: s.not_before_of(
                        s.standing("n₁", 1, true, true),
                        s.standing("n₂", 3, true, true)
                    )
                }
            ),
