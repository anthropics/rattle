// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedFunctionType`: a λ, or something applied to an argument, stands at a type that cannot take it, or that is not known yet.

use super::clauses::{BinderSort, Operator, Undetermined, dimension_names};
use super::matches::{HeadKind, Of};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ExpectedFunctionType {
    /// Something is applied to an argument, and its type is not determined yet.
    AppliedAtAnOpenType = "applied-at-an-open-type" { undetermined: Box<Undetermined> },
    /// Something is applied to an argument, and its type is no function type and no extension type.
    AppliedAtNoFunctionType = "applied-at-no-function-type" {
        actual: ShownTerm,
        /// where that type takes no argument whatever comes, and the call's head has a name
        left_over: Option<LeftOver>,
        reason: Reason,
    },
    /// A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all.
    ClauseBindsTooFewDimensions = "clause-binds-too-few-dimensions" {
        writes: usize,
        arity: usize,
        /// the signature from the first of those patterns on
        expected: ShownTerm,
        reason: Reason,
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        in_the_match: Option<Box<Of>>,
    },
    /// An element of an extension type is applied to fewer dimensions than the type has.
    CubeAppliedToTooFewDimensions = "cube-applied-to-too-few-dimensions" {
        given: usize,
        arity: usize,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no function type.
    DeclaredImplicitAtNoFunctionType = "declared-implicit-at-no-function-type" {
        head: Box<NamedItem>,
        implicit: Box<NamedItem>,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A dimension is applied to an argument.
    DimensionAppliedToAnArgument = "dimension-applied-to-an-argument",
    /// A λ is checked against a type that is not determined yet.
    LambdaAtAnOpenType = "lambda-at-an-open-type" { undetermined: Box<Undetermined> },
    /// At one of a λ's binders the type that it is checked against is no function type (at a named binder, no extension type either).
    LambdaAtNoFunctionType = "lambda-at-no-function-type" {
        at: AtBinder,
        /// how many of the λ's binders were bound before this one
        bound_already: usize,
        /// how many are left, this one among them
        left: usize,
        /// the type at this binder
        expected: ShownTerm,
        /// the type waits for a definition to unfold, as the reason says: it may have room yet
        waits: bool,
        reason: Reason,
    },
    /// A λ, with those directly nested in its body, binds fewer dimensions than the extension type that it is checked against has.
    LambdaBindsTooFewDimensions = "lambda-binds-too-few-dimensions" {
        binds: usize,
        arity: usize,
        expected: ShownTerm,
        reason: Reason,
    },
    /// `elim [ … ]`, which matches on the first explicit argument of the type that is expected, stands at a function type that after its implicit arguments has no argument, or one at which no
    /// constructor can be matched: a dimension, a cofibration, a hypothesis, or an argument whose type is no data type (the matches specification, 12.2).
    MatchGoalHasNoArgumentToMatchOn = "match-goal-has-no-argument-to-match-on" {
        of: Box<Of>,
        /// the type that is expected of the `elim`
        goal: ShownTerm,
        /// what it has where an argument to match on is wanted
        lacks: NoArgumentToMatchOn,
        /// Where a type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        reason: Reason,
    },
    /// `elim [ … ]`, which is a function, stands where the type that is expected is no function type (the matches specification, 12.2).
    MatchGoalIsNoFunction = "match-goal-is-no-function" {
        of: Box<Of>,
        /// the type that is expected of the `elim`
        goal: ShownTerm,
        /// the head form of that type
        head: HeadKind,
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        reason: Reason,
    },
    /// A section leaves a place open where its operator's type takes no argument, or is not determined yet.
    OpenPlaceOfASectionTakesNoArgument = "open-place-of-a-section-takes-no-argument" {
        of: Operator,
        /// the operator's type at that place
        at: ShownTerm,
        /// that type is not determined yet
        open: bool,
        reason: Reason,
    },
    /// A section has fewer operand places left than the extension type that its operator has come to has dimensions.
    OperandsOfASectionShortOfACube = "operands-of-a-section-short-of-a-cube" {
        of: Operator,
        left: usize,
        arity: usize,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A clause has a pattern where its function's signature is no function type.
    PatternAtNoFunctionType = "pattern-at-no-function-type" {
        /// the name that the pattern binds; none: antt went under a binder that the clause does not write
        pattern: Option<NamedItem>,
        /// the signature at the pattern
        expected: ShownTerm,
        reason: Reason,
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        in_the_match: Option<Box<Of>>,
        /// there: how many explicit patterns each clause writes
        written: Option<u32>,
        /// there: how many explicit arguments the declared type has
        declared: Option<u32>,
    },
    /// A section has fewer places left open than the extension type that it is checked against has dimensions.
    SectionAtACubeOfMoreDimensions = "section-at-a-cube-of-more-dimensions" {
        open: usize,
        arity: usize,
        expected: ShownTerm,
        reason: Reason,
    },
    /// A constructor's section leaves more places open than the type that it is checked against binds arguments before its data type.
    SectionLeavesMoreOpenThanIsBound = "section-leaves-more-open-than-is-bound" {
        open: usize,
        expected: ShownTerm,
        binds: usize,
        reason: Reason,
    },
    /// A section leaves more places open than the type that it is checked against binds arguments.
    SectionOfMorePlacesThanAreBound = "section-of-more-places-than-are-bound" {
        open: usize,
        bound: usize,
        /// what the type is after those
        expected: ShownTerm,
        reason: Reason,
    },
}
}

shaped! {
/// A binder of a λ.
pub enum AtBinder {
    /// a name, or `_`
    Name { written: NamedItem },
    /// a tuple pattern
    TuplePattern,
    /// a record's pattern
    PatternOfARecord,
}
}

shaped! {
/// The explicit arguments that a call writes beyond what its head takes.
pub struct LeftOver {
    /// how many, the one that is refused among them
    pub arguments: usize,
    pub head: NamedItem,
}
}

shaped! {
/// What a function type has where an `elim [ … ]` wants an argument to match on.
pub enum NoArgumentToMatchOn {
    /// no explicit argument: what is left of the type after its implicit arguments, and that type's head form
    None { rest: ShownTerm, head: HeadKind },
    /// an argument of one of the three sorts that only a binder ranges over
    OfABinderSort { sort: BinderSort },
    /// an argument whose type is no data type
    AtNoDataType { ty: ShownTerm, head: HeadKind },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AppliedAtAnOpenType { undetermined } => {
                to.words("this is applied to an argument but has a type not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("give the applied term a type (annotate its binder, `λ (f : …). …`, or bind it with a typed `let`)");
            }
            Finding::AppliedAtNoFunctionType {
                actual,
                left_over,
                reason,
            } => {
                to.words("this is applied to an argument but has type `")
                    .term(actual)
                    .words("`, which is not a function or extension (path) type");
                if let Some(LeftOver { arguments, head }) = left_over {
                    to.may_do(&[], false, |to| {
                        to.words(" — this call writes ").number(*arguments as u64);
                        to.words(match arguments {
                            1 => " explicit argument more than `",
                            _ => " explicit arguments more than `",
                        })
                        .name(head)
                        .words("` takes");
                    });
                }
                to.clause(reason);
            }
            Finding::DimensionAppliedToAnArgument => {
                to.words("this is a dimension, of type `𝕀`, and takes no argument: at a path type, a `λ` or a clause's pattern binds a dimension");
            }
            Finding::ClauseBindsTooFewDimensions {
                writes,
                arity,
                expected,
                reason,
                in_the_match,
            } => {
                // (the compiler of matches finds it of all the clauses at once, and stands at the function)
                let (who, from) = match in_the_match {
                    Some(_) => ("each clause writes ", "the first of them"),
                    None => ("this clause writes ", "this pattern"),
                };
                to.words(who)
                    .number(*writes as u64)
                    .words(" of the ")
                    .number(*arity as u64)
                    .words(" dimension patterns, but an extension type's elements bind all its dimensions at once; the signature from ")
                    .words(from)
                    .words(" on is the ")
                    .number(*arity as u64)
                    .words("-dimensional extension type `")
                    .term(expected)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write all ")
                    .number(*arity as u64)
                    .words(" dimension patterns, or none and bind the dimensions on the right (with two dimensions, `… = λ i j. …`)");
            }
            Finding::CubeAppliedToTooFewDimensions {
                given,
                arity,
                actual,
                reason,
            } => {
                to.words("this is applied to ")
                    .number(*given as u64)
                    .words(
                        " dimension(s), but there is no partially applied cube; its type is the ",
                    )
                    .number(*arity as u64)
                    .words("-dimensional extension type `")
                    .term(actual)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("apply it to all ")
                    .number(*arity as u64)
                    .words(" of its dimensions at once (to use it partly applied, η-expand: `λ ");
                dimension_names(to, arity - given);
                to.words(". e r̄ ");
                dimension_names(to, arity - given);
                to.words("`, `r̄` standing for the ")
                    .number(*given as u64)
                    .words(" dimension argument(s) already written)");
            }
            Finding::DeclaredImplicitAtNoFunctionType {
                head,
                implicit,
                actual,
                reason,
            } => {
