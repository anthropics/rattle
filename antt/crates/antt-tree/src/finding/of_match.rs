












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
                ("mutual-functions-in-different-universes", K::TypeMismatch)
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
                K::NotYetSupported,
                K::NotYetSupported,
                K::NotYetSupported,
                K::NotYetSupported,
                K::NotYetSupported,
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
            "elaboration-met-a-limit",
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
            ("clause-binds-too-few-dimensions", K::ExpectedFunctionType)
            ("match-hypothesis-on-a-nested-pattern", K::Scope)
            (code, K::IndexEquationNotSolved)
            (code, K::Internal)
            (code, K::NotYetSupported)
            ),
            ),
            ),
            ),
            ),
            _ => ("match-pattern-at-a-pretype", K::Unsupported),
            declared: Some(_), ..
            EntryKind::Cube => ("match-pattern-at-a-dimension", K::TypeMismatch),
            false => ("match-tuple-pattern-at-no-record", K::ExpectedRecord),
            K::ClauseNotConfirmed,
            K::ConstructorArity,
            K::ConstructorArity,
            K::DependsOnUnadmitted,
            K::ExpectedFunctionType,
            K::ExpectedRecord,
            K::IndexEquationNotSolved,
            K::KernelRejected(KernelKind::ResourceLimit),
            K::MissingCases,
            K::MissingCases,
            K::NotExactSplit,
            K::NotStructural,
            K::NotStructural,
            K::NotStructural,
            K::NotStructural,
            K::NotStructural,
            K::NotStructural,
            K::NotStructural,
            K::NotYetSupported,
            K::TypeMismatch,
            let code = match &stuck.at {
            let code = match fault {
            let code = match what {
            Misfit::Hidden(..) => ("pattern-of-a-record-with-private-fields", K::Scope),
            Misfit::LeftOut(_) => ("pattern-of-a-record-leaves-out-a-field", K::TypeMismatch),
            Misfit::NamesAHiddenOne(..) => ("private-field", K::Scope),
            Misfit::NoSuchField(_) => ("has-no-field", K::TypeMismatch),
            Misfit::TakesImplicits(_) => ("pattern-binds-a-field-with-implicits", K::TypeMismatch),
            Misfit::Twice(_) => ("field-twice-in-a-pattern", K::TypeMismatch),
            MutualWhy::LevelArguments => (
            MutualWhy::ParameterKinds { .. } => (
            MutualWhy::Parameters(..) => (
            MutualWhy::Signature => (
            MutualWhy::Stays(_) => (
            MutualWhy::Universes { .. } => {
            true => ("match-records-pattern-at-no-record", K::ExpectedRecord),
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
        ),
        f.write_str(self.0.case.taken.why.name())
        self.0.holds.iter().copied().for_each(f)
        std::rc::Rc::ptr_eq(&self.0, &other.0)
        Why::ArgumentOfACallAtNoRecord { .. } => (
        Why::Arity {
        Why::Arity { declared: None, .. } => (
        Why::CallDiffers { .. } => (
        Why::CallHasNoHead { .. } => (
        Why::CallsEquationFails { .. } => ("match-equation-of-a-call-fails", K::NotStructural),
        Why::CaseLeftOut { .. } => (
        Why::ClauseNotConfirmed { .. } => (
        Why::ConstructorArity { .. } => ("match-constructor-arity", K::ConstructorArity),
        Why::ConstructorOfTwoTypes { .. } => ("match-constructor-of-two-types", K::CannotInfer),
        Why::CoversNothing { .. } => ("match-clause-covers-nothing", K::UnreachableClause),
        Why::ExpectedRecord { labeled, .. } => match labeled {
        Why::FaceNotMet { .. } => ("match-face-not-met", K::BoundaryMismatch),
        Why::FieldNamedAgain { .. } => ("implicit-named-again", K::TypeMismatch),
        Why::GoalHasNoArgument { .. } => (
        Why::GoalIsAPretype { .. } => ("match-goal-is-a-pretype", K::ExpectedType),
        Why::GoalIsNoFunction { .. } => ("match-goal-is-no-function", K::ExpectedFunctionType),
        Why::HypothesisBlank { .. } => ("match-blank-of-a-hypothesis-undecided", K::CannotInfer),
        Why::HypothesisOfNoRecursiveField { .. } => (
        Why::HypothesisOnANestedPattern { .. } => {
        Why::HypothesisWhereNoMotiveIsWritten { .. } => (
        Why::Inaccessible { .. } => (
        Why::IndexLeaf { .. } => (
        Why::Internal(fault) => {
        Why::LabelsDoNotFit { misfit, .. } => match misfit {
        Why::Limit { .. } => (
        Why::MissingCase { absurd: false, .. } => ("match-missing-case", K::MissingCases),
        Why::MissingCase { absurd: true, .. } => (
        Why::MutualBlock { which, .. } => match which {
        Why::NamedOutOfOrder { .. } => (
        Why::NoBelow { .. } => ("match-call-too-deep-for-its-type", K::NotStructural),
        Why::NoChoiceServes { .. } => (
        Why::NoExpectedType => ("match-no-expected-type", K::CannotInfer),
        Why::NonLinear { .. } => ("match-name-bound-twice", K::Scope),
        Why::NoRecursionVariable { .. } => (
        Why::NoSuchField { .. } => ("match-no-such-implicit-field", K::ConstructorArity),
        Why::NotData { .. } => ("match-on-no-data-type", K::ExpectedDataType),
        Why::NotDesigned { what, .. } => {
        Why::NotExactSplit { .. } => ("match-not-exact-split", K::NotExactSplit),
        Why::NotStructural { .. } => ("match-not-structural", K::NotStructural),
        Why::Overlap { .. } => ("match-overlap", K::OverlappingClauses),
        Why::ParametersInTheReach { .. } => (
        Why::PatternAtAPretype { entry, .. } => match entry.kind {
        Why::ReachNotMovable { .. } => (
        Why::RefusedOutside => ("match-refused-outside", K::Internal),
        Why::RestsOn { .. } => (
        Why::Scope { .. } => ("match-hypothesis-named-in-a-clause", K::Scope),
        Why::SplitInsideACube { .. } => ("match-split-inside-a-cube", K::NotYetSupported),
        Why::StaysOver { .. } => (
        Why::Stuck(stuck) => {
        Why::TooFewDimensions { .. } => {
        Why::TupleArity { .. } => ("tuple-pattern-of-another-length", K::TypeMismatch),
        Why::Unreachable { .. } => ("match-unreachable-clause", K::UnreachableClause),
        Why::WaitsOn { .. } => ("match-needs-what-is-still-open", K::CannotInfer),
        Why::WrongConstructor { .. } => ("match-wrong-constructor", K::ConstructorOfWrongType),
        }
        }
        }
        }
        }
        } => ("pattern-at-no-function-type", K::ExpectedFunctionType),
        },
        },
        },
        },
    /// a handle whose context is the one around the match
    /// all the missing cases, if they were sought
    /// of a missing case: the binders at which an absurd split was admitted
    /// the functions that are compiled together, with their types; none for an `elim`
    /// the handles in all of this
    /// the level of the match's first own binder
    /// the place of the `elim`, or of the first function's name
    /// the search for them was broken off: how many more it had met
    /// under a written motive, the constructor whose cases are gone through
    /// where a call was being served: the number of the function that it calls
    Finding::new(at, Matter::OfAMatch { kind, code, whole })
    fn each(&self, f: &mut dyn FnMut(Held)) {
    fn eq(&self, other: &Whole) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let (code, kind) = code_and_kind(&it.case.taken.why);
    let whole = Some(Whole(std::rc::Rc::new(it)));
    match why {
    pub at: Place,
    pub base: u32,
    pub calls: Option<Calls<Shown>>,
    pub case: Case,
    pub cases_of: Option<Con>,
    pub empty: Vec<u32>,
    pub here: Shown,
    pub holds: Vec<Held>,
    pub members: Vec<(DeclId, Shown)>,
    pub missing: Vec<Case>,
    pub outer: Shown,
    pub serving: Option<u32>,
    pub taken: Taken<Handed>,
    pub unlisted: Option<u32>,
    type At = Place;
    type Clo = ();
    type Cof = Shown;
    type Con = Con;
    type Field = Sym;
    type Kernel = ();
    type Limit = ();
    type Lv = ShownLevel;
    type Meta = Meta;
    type Record = u32;
    type Sort = Sort;
    type Tm = ();
    type V = Shown;
    type Var = u32;
    }
    }
    }
    }
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The match compiler's refusals as findings (matches 18.2, 18.3).
/// One refusal of the compiler's, and a handle whose context is the one in which it was made.
/// The compiler's data as a finding holds them. A binder is its level; a `PatVar` is the number of the tree's `Var`.
/// The refusal with all that was in hand.
impl Eq for Whole {}
impl Holds for Whole {
impl PartialEq for Whole {
impl std::fmt::Debug for Whole {
impl Types for Handed {
pub fn code_and_kind<T: Types>(why: &Why<T>) -> (&'static str, K) {
pub fn whole(it: Refused, at: Place) -> Finding {
pub struct Case {
pub struct Handed;
pub struct Refused {
pub struct Whole(pub std::rc::Rc<Refused>);
use antt_matches::judge::map::Taken;
use antt_matches::sem::Types;
use antt_matches::why::{EntryKind, Fault, Misfit, MutualWhy, StuckAt, Undesigned, Why};
use crate::ids::{Con, Sort};
use crate::syntax::DeclId;
use super::{Calls, ShownLevel, Sym};
use super::{Finding, Held, Holds, KernelKind, Kind as K, Matter, Meta, Place, Shown};
}
}
}
}
}
}
}
}
