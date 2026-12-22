







                            "`, is not yet determined, so the binder's type cannot be read off it"
                            "`, which is not a function or extension (path) type"
                            .number((bound_already + left) as u64)
                            .number(*bound_already as u64)
                            .words(" binders, but its type has room for only ")
                            .words(": at ");
                            1 => " explicit argument more than `",
                            _ => " explicit arguments more than `",
                            AtBinder::Name { written } => to.words("`").name(written).words("`"),
                            AtBinder::PatternOfARecord => to.words("its record's pattern"),
                            AtBinder::TuplePattern => to.words("its tuple pattern"),
                            BinderSort::Cofibrations => "a cofibration",
                            BinderSort::Interval => "a dimension",
                            BinderSort::Proofs => "a hypothesis `[φ]`",
                        " dimension(s), but there is no partially applied cube; its type is the ",
                        " explicit argument"
                        " explicit arguments"
                        .clause(head),
                        .clause(head),
                        .name(head)
                        .term(rest)
                        .term(ty)
                        .words(", at which no constructor can be matched"),
                        .words("` takes");
                        .words("`, ")
                        .words("`, is ")
                        .words("and that argument is ")
                        .words("and that argument's type, `")
                        .words("which has none: after its implicit arguments it is `")
                        .words(match sort {
                        _ => "`, which is not a function type",
                        AtBinder::Name { .. } => {
                        false => "`, takes no argument",
                        match at {
                        to.words(" the type is `");
                        to.words(" — this call writes ").number(*arguments as u64);
                        to.words("this λ has ")
                        to.words("this λ is checked against `");
                        to.words(match arguments {
                        true => {
                        }
                        }
                        })
                        })
                        };
                    )
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .braced(implicit)
                    .clause(head);
                    .clause(of)
                    .clause(of)
                    .clause(reason)
                    .clause(reason)
                    .clause(reason)
                    .clause(reason)
                    .clause(reason)
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .name(head)
                    .name(head)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*arity as u64)
                    .number(*binds as u64)
                    .number(*binds as u64)
                    .number(*bound as u64)
                    .number(*given as u64)
                    .number(*given as u64)
                    .number(*left as u64)
                    .number(*open as u64)
                    .number(*open as u64)
                    .number(*open as u64)
                    .number(*open as u64)
                    .number(*open as u64)
                    .number(*writes as u64)
                    .number(u64::from(*declared))
                    .number(u64::from(*declared))
                    .number(u64::from(*written))
                    .term(actual)
                    .term(actual)
                    .term(actual)
                    .term(actual)
                    .term(at)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(goal)
                    .term(goal)
                    .words(
                    .words(" argument place(s) open, so it denotes a function of ")
                    .words(" argument place(s) open, so it denotes a function of ")
                    .words(" argument(s) before the data type")
                    .words(" argument(s), but the type it is checked against binds ")
                    .words(" argument(s), but the type it is checked against is `")
                    .words(" at once")
                    .words(" dimension argument(s) already written)");
                    .words(" dimension binders")
                    .words(" dimension patterns, but an extension type's elements bind all its dimensions at once; the signature from ")
                    .words(" dimension patterns, or none and bind the dimensions on the right (with two dimensions, `… = λ i j. …`)");
                    .words(" dimensions at once: `")
                    .words(" dimensions in this λ (η-expanding the body if it is a function of the remaining ones: `λ ");
                    .words(" dimensions of the extension type `")
                    .words(" has ")
                    .words(" in each clause and bind the rest in the body by `λ`, or give the type more arguments");
                    .words(" leaves an argument place open, but its type at that place, `")
                    .words(" of its dimensions at once (to use it partly applied, η-expand: `λ ");
                    .words(" of the ")
                    .words(" of the ")
                    .words(" of them and is then `")
                    .words(" on is the ")
                    .words(" operand place(s) left where its type is a ")
                    .words(" place(s) open, but it is checked against the ")
                    .words(", and the declared type has only ")
                    .words("-dimensional extension type (antt's docs/kernel/extension-types.md §2), which takes all ")
                    .words("-dimensional extension type `")
                    .words("-dimensional extension type `")
                    .words("-dimensional extension type `")
                    .words(": after that it is `")
                    .words("` at this position, but after the arguments before it `")
                    .words("` it is checked against, whose elements abstract all ")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`'s declared type has an implicit argument `")
                    .words("`'s type is `")
                    .words("`, ");
                    .words("`, is ")
                    .words("`, not a function or extension (path) type")
                    .words("`, not a function type")
                    .words("`, which a λ enters by exactly ")
                    .words("`, which binds ")
                    .words("`, which is not a function or extension (path) type");
                    .words("apply it to all ")
                    .words("bind all ")
                    .words("to match on a value `e`, write `elim e [ … ]`");
                    .words("to match on a value `e`, write `elim e [ … ]`");
                    .words("write ")
                    .words("write a λ instead");
                    .words("write all ")
                    .words(from)
                    .words(if *declared == 1 {
                    .words(match at {
                    .words(match open {
                    .words(patterns(*declared))
                    .words(patterns(*written))
                    false => {
                    NoArgumentToMatchOn::AtNoDataType { ty, head } => to
                    NoArgumentToMatchOn::None { rest, head } => to
                    NoArgumentToMatchOn::OfABinderSort { sort } => to
                    None => ("this clause writes ", "this pattern"),
                    return;
                    return;
                    Some(_) => ("each clause writes ", "the first of them"),
                    to.clause(reason);
                    to.clause(reason);
                    to.may_do(&[], false, |to| {
                    true => {
                    }
                    }
                    } else {
                    })
                    })
                    })
                    });
                ..
                ..
                // (Both numbers are told where the type has run out.)
                // (the compiler of matches finds it of all the clauses at once, and stands at the function)
                // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                actual,
                actual,
                actual,
                actual,
                arity,
                arity,
                arity,
                arity,
                arity,
                at,
                at,
                binds,
                binds,
                bound,
                bound_already,
                declared: Some(declared),
                dimension_names(to, *arity);
                dimension_names(to, *arity);
                dimension_names(to, arity - given);
                dimension_names(to, arity - given);
                expected,
                expected,
                expected,
                expected,
                expected,
                expected,
                expected,
                expected, reason, ..
                given,
                goal,
                goal, head, reason, ..
                head,
                if !reason.0.is_empty() {
                if !reason.0.is_empty() {
                if let Some(LeftOver { arguments, head }) = left_over {
                implicit,
                in_the_match,
                lacks,
                left,
                left,
                left_over,
                let (who, from) = match in_the_match {
                let patterns = |n: u32| if n == 1 { " pattern" } else { " patterns" };
                match *bound_already > 0 && !waits {
                match lacks {
                of,
                of,
                open,
                open,
                open,
                open,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                to.advice()
                to.advice()
                to.clause(reason);
                to.term(expected)
                to.words(". e ");
                to.words(". e r̄ ");
                to.words("`")
                to.words("`)");
                to.words("`, `r̄` standing for the ")
                to.words("`elim [ … ]` is a function, and the type that is expected here, `")
                to.words("`elim [ … ]` matches on the first explicit argument of the type that is expected here, `")
                to.words("give the applied term a type (annotate its binder, `λ (f : …). …`, or bind it with a typed `let`)");
                to.words("put the λ under a typed `let`");
                to.words("the clauses write ")
                to.words("this is a dimension, of type `𝕀`, and takes no argument: at a path type, a `λ` or a clause's pattern binds a dimension");
                to.words("this is applied to ")
                to.words("this is applied to an argument but has a type not yet determined here");
                to.words("this is applied to an argument but has type `")
                to.words("this pattern needs a function (or path) type to bind, but the signature at this point is `")
                to.words("this section leaves ")
                to.words("this section leaves ")
                to.words("this section leaves ")
                to.words("this section of ")
                to.words("this section of ")
                to.words("this λ binds ")
                to.words("this λ is checked against a type not yet determined here");
                to.words(who)
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                waits,
                writes,
                written: Some(written),
                }
                }
                }
                }
                };
                };
            // (12.2: the form opens the leading implicit binders and matches on the first explicit one.)
            // (The compiler of matches finds it of all the clauses at once, and stands at the function: so it counts, and points at no one pattern.)
            _ => None,
            Finding::AppliedAtAnOpenType { undetermined } => {
            Finding::AppliedAtNoFunctionType {
            Finding::ClauseBindsTooFewDimensions {
            Finding::ClauseBindsTooFewDimensions { in_the_match, .. }
            Finding::CubeAppliedToTooFewDimensions {
            Finding::DeclaredImplicitAtNoFunctionType {
            Finding::DimensionAppliedToAnArgument => {
            Finding::LambdaAtAnOpenType { undetermined } => {
            Finding::LambdaAtNoFunctionType {
            Finding::LambdaBindsTooFewDimensions {
            Finding::MatchGoalHasNoArgumentToMatchOn {
            Finding::MatchGoalHasNoArgumentToMatchOn { of, .. }
            Finding::MatchGoalIsNoFunction {
            Finding::OpenPlaceOfASectionTakesNoArgument {
            Finding::OperandsOfASectionShortOfACube {
            Finding::PatternAtNoFunctionType {
            Finding::PatternAtNoFunctionType {
            Finding::SectionAtACubeOfMoreDimensions {
            Finding::SectionLeavesMoreOpenThanIsBound {
            Finding::SectionOfMorePlacesThanAreBound {
            | Finding::MatchGoalIsNoFunction { of, .. } => Some(of),
            | Finding::PatternAtNoFunctionType { in_the_match, .. } => in_the_match.as_deref(),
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
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
        /// how many are left, this one among them
        /// how many of the λ's binders were bound before this one
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        /// of which match it is a refusal, where the compiler of matches finds it: in clauses that match
        /// that type is not determined yet
        /// the head form of that type
        /// the name that the pattern binds; none: antt went under a binder that the clause does not write
        /// the operator's type at that place
        /// the signature at the pattern
        /// the signature from the first of those patterns on
        /// the type at this binder
        /// the type that is expected of the `elim`
        /// the type that is expected of the `elim`
        /// the type waits for a definition to unfold, as the reason says: it may have room yet
        /// there: how many explicit arguments the declared type has
        /// there: how many explicit patterns each clause writes
        /// what it has where an argument to match on is wanted
        /// what the type is after those
        /// Where a type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        /// where that type takes no argument whatever comes, and the call's head has a name
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        actual: ShownTerm,
        actual: ShownTerm,
        actual: ShownTerm,
        actual: ShownTerm,
        arity: usize,
        arity: usize,
        arity: usize,
        arity: usize,
        arity: usize,
        at: AtBinder,
        at: ShownTerm,
        binds: usize,
        binds: usize,
        bound: usize,
        bound_already: usize,
        declared: Option<u32>,
        expected: ShownTerm,
        expected: ShownTerm,
        expected: ShownTerm,
        expected: ShownTerm,
        expected: ShownTerm,
        expected: ShownTerm,
        expected: ShownTerm,
        given: usize,
        goal: ShownTerm,
        goal: ShownTerm,
        head: Box<NamedItem>,
        head: HeadKind,
        implicit: Box<NamedItem>,
        in_the_match: Option<Box<Of>>,
        in_the_match: Option<Box<Of>>,
        lacks: NoArgumentToMatchOn,
        left: usize,
        left: usize,
        left_over: Option<LeftOver>,
        match self {
        match self {
        of: Box<Of>,
        of: Box<Of>,
        of: Operator,
        of: Operator,
        open: bool,
        open: usize,
        open: usize,
        open: usize,
        pattern: Option<NamedItem>,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        waits: bool,
        writes: usize,
        written: Option<u32>,
        }
        }
    /// `elim [ … ]`, which is a function, stands where the type that is expected is no function type (the matches specification, 12.2).
    /// `elim [ … ]`, which matches on the first explicit argument of the type that is expected, stands at a function type that after its implicit arguments has no argument, or one at which no
    /// A clause has a pattern where its function's signature is no function type.
    /// A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all.
    /// A constructor's section leaves more places open than the type that it is checked against binds arguments before its data type.
    /// A dimension is applied to an argument.
    /// A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no function type.
    /// a name, or `_`
    /// a record's pattern
    /// A section has fewer operand places left than the extension type that its operator has come to has dimensions.
    /// A section has fewer places left open than the extension type that it is checked against has dimensions.
    /// A section leaves a place open where its operator's type takes no argument, or is not determined yet.
    /// A section leaves more places open than the type that it is checked against binds arguments.
    /// a tuple pattern
    /// A λ is checked against a type that is not determined yet.
    /// A λ, with those directly nested in its body, binds fewer dimensions than the extension type that it is checked against has.
    /// an argument of one of the three sorts that only a binder ranges over
    /// an argument whose type is no data type
    /// An element of an extension type is applied to fewer dimensions than the type has.
    /// At one of a λ's binders the type that it is checked against is no function type (at a named binder, no extension type either).
    /// constructor can be matched: a dimension, a cofibration, a hypothesis, or an argument whose type is no data type (the matches specification, 12.2).
    /// how many, the one that is refused among them
    /// no explicit argument: what is left of the type after its implicit arguments, and that type's head form
    /// Of which match it is a refusal, if it is one of the compiler of matches' ([`super::Matter::of_a_match`]).
    /// Something is applied to an argument, and its type is no function type and no extension type.
    /// Something is applied to an argument, and its type is not determined yet.
    AppliedAtAnOpenType = "applied-at-an-open-type" { undetermined: Box<Undetermined> },
    AppliedAtNoFunctionType = "applied-at-no-function-type" {
    AtNoDataType { ty: ShownTerm, head: HeadKind },
    ClauseBindsTooFewDimensions = "clause-binds-too-few-dimensions" {
    CubeAppliedToTooFewDimensions = "cube-applied-to-too-few-dimensions" {
    DeclaredImplicitAtNoFunctionType = "declared-implicit-at-no-function-type" {
    DimensionAppliedToAnArgument = "dimension-applied-to-an-argument",
    fn word(&self, to: &mut Wording) {
    LambdaAtAnOpenType = "lambda-at-an-open-type" { undetermined: Box<Undetermined> },
    LambdaAtNoFunctionType = "lambda-at-no-function-type" {
    LambdaBindsTooFewDimensions = "lambda-binds-too-few-dimensions" {
    MatchGoalHasNoArgumentToMatchOn = "match-goal-has-no-argument-to-match-on" {
    MatchGoalIsNoFunction = "match-goal-is-no-function" {
    Name { written: NamedItem },
    None { rest: ShownTerm, head: HeadKind },
    OfABinderSort { sort: BinderSort },
    OpenPlaceOfASectionTakesNoArgument = "open-place-of-a-section-takes-no-argument" {
    OperandsOfASectionShortOfACube = "operands-of-a-section-short-of-a-cube" {
    PatternAtNoFunctionType = "pattern-at-no-function-type" {
    PatternOfARecord,
    pub arguments: usize,
    pub head: NamedItem,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    SectionAtACubeOfMoreDimensions = "section-at-a-cube-of-more-dimensions" {
    SectionLeavesMoreOpenThanIsBound = "section-leaves-more-open-than-is-bound" {
    SectionOfMorePlacesThanAreBound = "section-of-more-places-than-are-bound" {
    TuplePattern,
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ExpectedFunctionType`: a λ, or something applied to an argument, stands at a type that cannot take it, or that is not known yet.
/// A binder of a λ.
/// The explicit arguments that a call writes beyond what its head takes.
/// What a function type has where an `elim [ … ]` wants an argument to match on.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum AtBinder {
pub enum Finding in ExpectedFunctionType {
pub enum NoArgumentToMatchOn {
pub struct LeftOver {
shaped! {
shaped! {
shaped! {
shaped! {
use super::clauses::{BinderSort, Operator, Undetermined, dimension_names};
use super::matches::{HeadKind, Of};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};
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
