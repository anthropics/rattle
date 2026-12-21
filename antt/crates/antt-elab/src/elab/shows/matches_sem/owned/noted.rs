// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is noted of a refusal before anything is read back.

use super::*;
use antt_matches::why::Misfit;

/// The code (18.3, rule C) and the kind of each refusal, BEFORE anything is read back: what [`owned`] notes first (18.2), since a limit can end the reading. The finding that is made afterward
/// has both from its own declaration, and is held to these (a debug assertion in `owned`).
pub(super) fn code_and_kind(why: &Why<Kernel>) -> (&'static str, EK) {
    match why {
        Why::Arity { declared: None, .. } => (
            "match-clauses-differ-in-their-number-of-patterns",
            EK::NotExactSplit,
        ),
        // (the elaborator's own code and kind for that fact, of a clause whose patterns are all names)
        Why::Arity {
            declared: Some(_), ..
        } => ("pattern-at-no-function-type", EK::ExpectedFunctionType),
        // (the elaborator's own, again)
        Why::TooFewDimensions { .. } => {
            ("clause-binds-too-few-dimensions", EK::ExpectedFunctionType)
        }
        Why::NonLinear { .. } => ("match-name-bound-twice", EK::Scope),
        Why::Scope { .. } => ("match-hypothesis-named-in-a-clause", EK::Scope),
        Why::Overlap { .. } => ("match-overlap", EK::OverlappingClauses),
        Why::CoversNothing { .. } => ("match-clause-covers-nothing", EK::UnreachableClause),
        Why::NotExactSplit { .. } => ("match-not-exact-split", EK::NotExactSplit),
        Why::WrongConstructor { .. } => ("match-wrong-constructor", EK::ConstructorOfWrongType),
        Why::ConstructorOfTwoTypes { .. } => ("match-constructor-of-two-types", EK::CannotInfer),
        Why::ConstructorArity { .. } => ("match-constructor-arity", EK::ConstructorArity),
        Why::NoSuchField { .. } => ("match-no-such-implicit-field", EK::ConstructorArity),
        // (the elaborator's own, which it tells of a function's implicit)
        Why::FieldNamedAgain { .. } => ("implicit-named-again", EK::TypeMismatch),
        Why::NamedOutOfOrder { .. } => (
            "match-implicit-field-named-out-of-order",
            EK::ConstructorArity,
        ),
        Why::Inaccessible { .. } => (
            "match-constructor-pattern-at-a-decided-value",
            EK::TypeMismatch,
        ),
        Why::MissingCase { absurd: false, .. } => ("match-missing-case", EK::MissingCases),
        Why::MissingCase { absurd: true, .. } => (
            "match-elim-with-no-cases-is-missing-a-case",
            EK::MissingCases,
        ),
        Why::CaseLeftOut { .. } => (
            "match-no-case-for-a-constructor-under-a-written-motive",
            EK::MissingCases,
        ),
        Why::Unreachable { .. } => ("match-unreachable-clause", EK::UnreachableClause),
        Why::NotData { .. } => ("match-on-no-data-type", EK::ExpectedDataType),
        Why::ExpectedRecord { labeled, .. } => match labeled {
            false => ("match-tuple-pattern-at-no-record", EK::ExpectedRecord),
            true => ("match-records-pattern-at-no-record", EK::ExpectedRecord),
        },
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        Why::LabelsDoNotFit { misfit, .. } => match misfit {
            Misfit::Hidden(..) => ("pattern-of-a-record-with-private-fields", EK::Scope),
            Misfit::NamesAHiddenOne(..) => ("private-field", EK::Scope),
            Misfit::Twice(_) => ("field-twice-in-a-pattern", EK::TypeMismatch),
            Misfit::NoSuchField(_) => ("has-no-field", EK::TypeMismatch),
            Misfit::LeftOut(_) => ("pattern-of-a-record-leaves-out-a-field", EK::TypeMismatch),
            Misfit::TakesImplicits(_) => ("pattern-binds-a-field-with-implicits", EK::TypeMismatch),
        },
        Why::ArgumentOfACallAtNoRecord { .. } => (
            "match-argument-of-a-call-is-at-no-record-type",
            EK::ExpectedRecord,
        ),
        // (the elaborator's own, which it tells of a λ's and a `let`'s pattern)
        Why::TupleArity { .. } => ("tuple-pattern-of-another-length", EK::TypeMismatch),
        Why::GoalIsAPretype { .. } => ("match-goal-is-a-pretype", EK::ExpectedType),
        Why::StaysOver { .. } => (
            "match-argument-at-a-pretype-depends-on-what-is-matched-on",
            EK::IndexEquationNotSolved,
        ),
        Why::SplitInsideACube { .. } => ("match-split-inside-a-cube", EK::NotYetSupported),
        Why::PatternAtAPretype { entry, .. } => match entry.kind {
            EntryKind::Cube => ("match-pattern-at-a-dimension", EK::TypeMismatch),
            _ => ("match-pattern-at-a-pretype", EK::Unsupported),
        },
        Why::NotDesigned { what, .. } => {
            let code = match what {
                Undesigned::Proof => "match-proof-among-the-arguments",
                Undesigned::BroughtInThatStays => {
                    "match-call-beside-a-dimension-or-an-argument-at-a-pretype"
                }
            };
            (code, EK::NotYetSupported)
        }
        Why::Stuck(stuck) => {
            let code = match &stuck.at {
                StuckAt::Stays { .. } => {
                    "match-equation-changes-the-type-of-an-argument-at-a-pretype"
                }
                StuckAt::Field { near: Some(_), .. }
                | StuckAt::BinderCrossing { near: Some(_), .. } => {
                    "match-equation-sides-are-the-same"
                }
                StuckAt::Field { .. } => "match-equation-solves-a-field-by-what-stands-after-it",
                StuckAt::LeftOut { .. } => {
                    "match-solving-an-equation-leaves-behind-what-depends-on-it"
                }
                StuckAt::CrossesACube { .. } => {
                    "match-equation-solves-across-a-dimension-with-faces"
                }
                StuckAt::BinderType { .. } => "match-type-of-an-equation-depends-on-what-it-solves",
                StuckAt::BinderCrossing { .. } => {
                    "match-equation-solves-a-variable-by-what-stands-after-it"
                }
                StuckAt::ASideMayBecomeAVariable { .. } => {
                    "match-side-of-an-equation-at-a-record-type-may-become-a-variable"
                }
                StuckAt::NoStep { .. } => "match-no-step-solves-the-equation",
            };
            (code, EK::IndexEquationNotSolved)
        }
        Why::NotStructural { .. } => ("match-not-structural", EK::NotStructural),
        Why::NoBelow { .. } => ("match-call-too-deep-for-its-type", EK::NotStructural),
        Why::ParametersInTheReach { .. } => (
            "match-parameter-depends-on-what-the-recursion-generalizes",
            EK::NotStructural,
        ),
        Why::ReachNotMovable { .. } => (
