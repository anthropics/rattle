



                    "match-call-beside-a-dimension-or-an-argument-at-a-pretype"
                    "match-equation-changes-the-type-of-an-argument-at-a-pretype"
                    "match-equation-sides-are-the-same"
                    "match-equation-solves-a-variable-by-what-stands-after-it"
                    "match-equation-solves-across-a-dimension-with-faces"
                    "match-internal-statement-and-term-differ-at-a-clauses-body"
                    "match-internal-statement-and-tree-differ-on-a-case"
                    "match-side-of-an-equation-at-a-record-type-may-become-a-variable"
                    "match-solving-an-equation-leaves-behind-what-depends-on-it"
                "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
                "match-mutual-functions-differ-in-level-arguments",
                "match-mutual-functions-differ-in-parameters",
                "match-mutual-functions-differ-in-the-kind-of-a-parameter",
                "match-mutual-functions-recurse-on-unrelated-types",
                ("mutual-functions-in-different-universes", EK::TypeMismatch)
                EK::NotYetSupported,
                EK::NotYetSupported,
                EK::NotYetSupported,
                EK::NotYetSupported,
                EK::NotYetSupported,
                Fault::DerivedLacks { .. } => "match-internal-derived-definition-wanting",
                Fault::IllTypedToAJudgment { .. } => "match-internal-value-ill-typed-at-a-judgment",
                Fault::KernelRefused { .. } => "match-internal-rejected-by-the-kernel",
                Fault::LeafDiffers { .. } => {
                Fault::NothingStopped => "match-internal-first-stop-asked-for-with-none",
                Fault::NoWitness { .. } => "match-internal-no-witness-found",
                Fault::StateBroken { .. } => "match-internal-state-breaks-an-invariant",
                Fault::WalkAndTreeDiffer { .. } => {
                Fault::WitnessDiffers(_) => "match-internal-witness-differs-from-its-value",
                Fault::WitnessNames { .. } => "match-internal-witness-names-what-it-avoids",
                StuckAt::ASideMayBecomeAVariable { .. } => {
                StuckAt::BinderCrossing { .. } => {
                StuckAt::BinderType { .. } => "match-type-of-an-equation-depends-on-what-it-solves",
                StuckAt::CrossesACube { .. } => {
                StuckAt::Field { .. } => "match-equation-solves-a-field-by-what-stands-after-it",
                StuckAt::Field { near: Some(_), .. }
                StuckAt::LeftOut { .. } => {
                StuckAt::NoStep { .. } => "match-no-step-solves-the-equation",
                StuckAt::Stays { .. } => {
                Undesigned::BroughtInThatStays => {
                Undesigned::Proof => "match-proof-among-the-arguments",
                | StuckAt::BinderCrossing { near: Some(_), .. } => {
                }
                }
                }
                }
                }
                }
                }
                }
                }
            "match-argument-at-a-pretype-depends-on-what-is-matched-on",
            "match-argument-of-a-call-is-at-no-record-type",
            "match-call-changes-an-argument-that-the-recursion-keeps",
            "match-call-lacks-the-constructor-of-the-pattern",
            "match-clause-does-not-hold-by-computation",
            "match-clauses-differ-in-their-number-of-patterns",
            "match-constructor-pattern-at-a-decided-value",
            "match-elim-with-no-cases-is-missing-a-case",
            "match-goal-has-no-argument-to-match-on",
            "match-hypothesis-of-no-recursive-field",
            "match-hypothesis-where-no-motive-is-written",
            "match-implicit-field-named-out-of-order",
            "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
            "match-mutual-function-has-no-argument-to-recurse-on",
            "match-needs-derived-definitions-that-were-not-admitted",
            "match-no-case-for-a-constructor-under-a-written-motive",
            "match-no-choice-of-arguments-serves-the-calls",
            "match-parameter-depends-on-what-the-recursion-generalizes",
            "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
            ("clause-binds-too-few-dimensions", EK::ExpectedFunctionType)
            ("match-hypothesis-on-a-nested-pattern", EK::Scope)
            (code, EK::IndexEquationNotSolved)
            (code, EK::Internal)
            (code, EK::NotYetSupported)
            ),
            ),
            ),
            ),
            ),
            // (a code that stood before this compiler, with its kind)
            _ => ("match-pattern-at-a-pretype", EK::Unsupported),
            declared: Some(_), ..
            EK::ClauseNotConfirmed,
            EK::ConstructorArity,
            EK::ConstructorArity,
            EK::DependsOnUnadmitted,
            EK::ExpectedFunctionType,
            EK::ExpectedRecord,
            EK::IndexEquationNotSolved,
            EK::MissingCases,
            EK::MissingCases,
            EK::NotExactSplit,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotStructural,
            EK::NotYetSupported,
            EK::TypeMismatch,
            EntryKind::Cube => ("match-pattern-at-a-dimension", EK::TypeMismatch),
            false => ("match-tuple-pattern-at-no-record", EK::ExpectedRecord),
            let code = match &stuck.at {
            let code = match fault {
            let code = match what {
            Misfit::Hidden(..) => ("pattern-of-a-record-with-private-fields", EK::Scope),
            Misfit::LeftOut(_) => ("pattern-of-a-record-leaves-out-a-field", EK::TypeMismatch),
            Misfit::NamesAHiddenOne(..) => ("private-field", EK::Scope),
            Misfit::NoSuchField(_) => ("has-no-field", EK::TypeMismatch),
            Misfit::TakesImplicits(_) => ("pattern-binds-a-field-with-implicits", EK::TypeMismatch),
            Misfit::Twice(_) => ("field-twice-in-a-pattern", EK::TypeMismatch),
            MutualWhy::LevelArguments => (
            MutualWhy::ParameterKinds { .. } => (
            MutualWhy::Parameters(..) => (
            MutualWhy::Signature => (
            MutualWhy::Stays(_) => (
            MutualWhy::Universes { .. } => {
            true => ("match-records-pattern-at-no-record", EK::ExpectedRecord),
            }
            };
            };
            };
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
        // (it cannot be made: `Kernel`'s `Types::Limit` has no value)
        // (the elaborator's own code and kind for that fact, of a clause whose patterns are all names)
        // (the elaborator's own, again)
        // (the elaborator's own, which it tells of a function's implicit)
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        _ => None,
        Why::ArgumentOfACallAtNoRecord { .. } => (
        Why::Arity {
        Why::Arity { declared: None, .. } => (
        Why::CallDiffers { .. } => (
        Why::CallHasNoHead { .. } => (
        Why::CallsEquationFails { .. } => ("match-equation-of-a-call-fails", EK::NotStructural),
        Why::CaseLeftOut { .. } => (
        Why::ClauseNotConfirmed { .. } => (
        Why::ConstructorArity { .. } => ("match-constructor-arity", EK::ConstructorArity),
        Why::ConstructorOfTwoTypes { .. } => ("match-constructor-of-two-types", EK::CannotInfer),
        Why::CoversNothing { .. } => ("match-clause-covers-nothing", EK::UnreachableClause),
        Why::ExpectedRecord { labeled, .. } => match labeled {
        Why::FaceNotMet { .. } => ("match-face-not-met", EK::BoundaryMismatch),
        Why::FieldNamedAgain { .. } => ("implicit-named-again", EK::TypeMismatch),
        Why::GoalHasNoArgument { .. } => (
        Why::GoalIsAPretype { .. } => ("match-goal-is-a-pretype", EK::ExpectedType),
        Why::GoalIsNoFunction { .. } => ("match-goal-is-no-function", EK::ExpectedFunctionType),
        Why::HypothesisBlank { .. } => ("match-blank-of-a-hypothesis-undecided", EK::CannotInfer),
        Why::HypothesisOfNoRecursiveField { .. } => (
        Why::HypothesisOnANestedPattern { .. } => {
        Why::HypothesisWhereNoMotiveIsWritten { .. } => (
        Why::Inaccessible { .. } => (
        Why::IndexLeaf { .. } => (
        Why::Internal(fault) => {
        Why::LabelsDoNotFit { misfit, .. } => match misfit {
        Why::Limit { limit, .. } => match *limit {},
        Why::MissingCase { absurd: false, .. } => ("match-missing-case", EK::MissingCases),
        Why::MissingCase { absurd: true, .. } => (
        Why::MutualBlock { which, .. } => match which {
        Why::NamedOutOfOrder { .. } => (
        Why::NoBelow { .. } => ("match-call-too-deep-for-its-type", EK::NotStructural),
        Why::NoChoiceServes { .. } => (
        Why::NoExpectedType => ("match-no-expected-type", EK::CannotInfer),
        Why::NonLinear { .. } => ("match-name-bound-twice", EK::Scope),
        Why::NoRecursionVariable { .. } => (
        Why::NoSuchField { .. } => ("match-no-such-implicit-field", EK::ConstructorArity),
        Why::NotData { .. } => ("match-on-no-data-type", EK::ExpectedDataType),
        Why::NotData { pattern, .. }
        Why::NotDesigned { what, .. } => {
        Why::NotExactSplit { .. } => ("match-not-exact-split", EK::NotExactSplit),
        Why::NotStructural { .. } => ("match-not-structural", EK::NotStructural),
        Why::Overlap { .. } => ("match-overlap", EK::OverlappingClauses),
        Why::ParametersInTheReach { .. } => (
        Why::PatternAtAPretype { entry, .. } => match entry.kind {
        Why::ReachNotMovable { .. } => (
        Why::RefusedOutside => ("match-refused-outside", EK::Internal),
        Why::RestsOn { .. } => (
        Why::Scope { .. } => ("match-hypothesis-named-in-a-clause", EK::Scope),
        Why::Scope { place, .. }
        Why::SplitInsideACube { .. } => ("match-split-inside-a-cube", EK::NotYetSupported),
        Why::StaysOver { .. } => (
        Why::Stuck(stuck) => Some(stuck.split),
        Why::Stuck(stuck) => {
        Why::TooFewDimensions { .. } => {
        Why::TupleArity { .. } => ("tuple-pattern-of-another-length", EK::TypeMismatch),
        Why::Unreachable { .. } => ("match-unreachable-clause", EK::UnreachableClause),
        Why::WaitsOn { .. } => ("match-needs-what-is-still-open", EK::CannotInfer),
        Why::WrongConstructor { .. } => ("match-wrong-constructor", EK::ConstructorOfWrongType),
        | Why::ConstructorArity { place, .. }
        | Why::ConstructorOfTwoTypes { place, .. }
        | Why::ExpectedRecord { pattern, .. }
        | Why::FieldNamedAgain { place, .. }
        | Why::Inaccessible { pattern, .. }
        | Why::LabelsDoNotFit { pattern, .. }
        | Why::NamedOutOfOrder { place, .. } => Some(*place),
        | Why::NoSuchField { place, .. }
        | Why::PatternAtAPretype { pattern, .. } => Some(*pattern),
        | Why::TupleArity { pattern, .. }
        | Why::WrongConstructor { place, .. }
        }
        }
        }
        }
        }
        } => ("pattern-at-no-function-type", EK::ExpectedFunctionType),
        },
        },
        },
        },
    match why {
    match why {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is noted of a refusal before anything is read back.
/// has both from its own declaration, and is held to these (a debug assertion in `owned`).
/// nothing of the case.)
/// refusal is then MOVED, from the split to the pattern of the case's own constructor: `Judge::pattern_of_the_case`. The split, which is the first clause's pattern there, is told nowhere: it says
/// tells the refusal says it, once (the matches specification, 18.2). [`owned`] holds the two together by a debug assertion, so that a maker which gives another place shows itself. (An equation's
/// The code (18.3, rule C) and the kind of each refusal, BEFORE anything is read back: what [`owned`] notes first (18.2), since a limit can end the reading. The finding that is made afterward
/// The place that the crate's refusal holds beside its span, where the two are one by the crate's own making: the pattern, or the split. The finding has no field for it: the span at which the crate
pub(super) fn code_and_kind(why: &Why<Kernel>) -> (&'static str, EK) {
pub(super) fn the_place_that_the_span_says(why: &Why<Kernel>) -> Option<Span> {
use antt_matches::why::Misfit;
use super::*;
}
}
