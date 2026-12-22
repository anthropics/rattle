




                            .advice()
                            .words("match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper");
                            .words("write a record's pattern, a variable or `_` here");
                            .words("write a tuple or a record's pattern, a variable or `_` here");
                        matches_words::or_the_body_under_a_let(to);
                        to.advice()
                        to.advice()
                        to.advice().words("write a variable or `_` here");
                        to.advice().words("write a variable or `_` here");
                        to.clause(reason);
                        to.words(" (a type that does not compute yet is not waited for)")
                    "a match on constructors stands here, and the type of what it matches on, `",
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .clause(reason)
                    .clause(reason)
                    .clause(reason)
                    .clause(reason);
                    .name(data_type)
                    .name(data_type)
                    .name(data_type)
                    .name(data_type)
                    .term(actual)
                    .term(actual)
                    .term(line)
                    .term(line)
                    .words("` applied to its parameters, but this line is not yet determined here");
                    .words("` has none")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`, the data type of what it moves, and give its parameters alone; this line comes to `")
                    .words("`, the type of this, has none")
                    .words("write `coe`");
                    .words("write `coe`, which moves along any line of types");
                    .words("write `coe`, which moves along any line of types");
                    .words("write `coe`, which moves along any line of types");
                    .words("write the data type's own name with its parameters and no index: antt reads the indices off the type of what the `tcoe` moves");
                    // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                    _ => {
                    HeadKind::DeclaredRecord => {
                    HeadKind::Record => {
                    HeadKind::Stuck => {
                    HeadKind::Stuck if !reason.0.is_empty() => {
                    HeadKind::Subtype => {
                    }
                    }
                    }
                    }
                    }
                    }
                )
                ..
                .clause(head);
                .term(&scrutinee.ty)
                .words("`, is ")
                data_type,
                data_type,
                head,
                line,
                match head {
                reason,
                reason,
                scrutinee,
                to.words(
                to.words("`elim … as` needs a scrutinee of a data type, but this one has a type not yet determined here");
                to.words("`elim … as` needs a scrutinee of a data type, but this one has type `")
                to.words("a `tcoe` moves an element of a data type that has indices, and `")
                to.words("a `tcoe` moves an element of a data type that has indices, but this has type `")
                to.words("a `tcoe` reads the indices off the type of what it moves, but this has a type not yet determined here");
                to.words("an `fcoe` moves between the indices of a data type, and `")
                to.words("give it a type: bind it with a typed `let`");
                to.words("give the scrutinee a type (annotate its binder, or bind it with a typed `let`)");
                to.words("the line of an `fcoe` is a data type applied to its parameters and indices, but this is `")
                to.words("the line of an `fcoe` is a data type applied to its parameters and indices, but this line is not yet determined here");
                to.words("the line of this `tcoe` is `")
                to.words("the line of this `tcoe` must begin with the name `")
                to.words("write it out");
                to.words("write the data type out");
                undetermined,
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                }
            _ => None,
            Finding::ElimWithAMotiveOnAnOpenType { undetermined } => {
            Finding::ElimWithAMotiveOnNoDataType { actual, reason } => {
            Finding::FcoeAtADataTypeWithoutIndices { data_type } => {
            Finding::LineOfAnFcoeIsNoDataType { line, reason } => {
            Finding::LineOfAnFcoeIsOpen { undetermined } => {
            Finding::LineOfATcoeIsAnother {
            Finding::LineOfATcoeIsOpen {
            Finding::MatchOnNoDataType {
            Finding::MatchOnNoDataType { of, .. } => Some(of),
            Finding::TcoeAtADataTypeWithoutIndices { data_type } => {
            Finding::TcoeOfAnOpenType { undetermined } => {
            Finding::TcoeOfNoDataType { actual, reason } => {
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
        /// the data type of what it moves
        /// the data type of what it moves
        /// the head form of that type
        /// the variable; none where what is matched on is no variable of the match
        /// what is matched on, with its type
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        data_type: NamedItem,
        data_type: NamedItem,
        head: HeadKind,
        line: ShownTerm,
        match self {
        match self {
        matched: Option<Box<Entry>>,
        of: Box<Of>,
        reason: Reason,
        reason: Reason,
        scrutinee: Box<Valued>,
        undetermined: Box<Undetermined>,
        }
        }
    /// A constructor pattern, or an `elim`, matches on something whose type is no data type, or is stuck (the matches specification, 5.1, 12.1, 13.3).
    /// The line of a `tcoe` is not determined yet.
    /// The line of a `tcoe` is not written as the data type of what the `tcoe` moves, applied to its parameters alone.
    /// The line of an `fcoe` is a data type that has no indices.
    /// The line of an `fcoe` is no data type.
    /// The line of an `fcoe` is not determined yet.
    /// The match that this finding refuses, if the compiler of matches raised it ([`super::Matter::of_a_match`]).
    /// The type of what a `tcoe` moves is not determined yet.
    /// The type of what an `elim … as` matches on is not determined yet. The error's place is the whole `elim`.
    /// What a `tcoe` moves is an element of a data type that has no indices.
    /// What a `tcoe` moves is an element of no data type.
    /// What an `elim … as` matches on is an element of no data type. The error's place is the whole `elim`.
    ElimWithAMotiveOnAnOpenType = "elim-with-a-motive-on-an-open-type" { undetermined: Box<Undetermined> },
    ElimWithAMotiveOnNoDataType = "elim-with-a-motive-on-no-data-type" { actual: ShownTerm, reason: Reason },
    FcoeAtADataTypeWithoutIndices = "fcoe-at-a-data-type-without-indices" { data_type: NamedItem },
    fn word(&self, to: &mut Wording) {
    LineOfAnFcoeIsNoDataType = "line-of-an-fcoe-is-no-data-type" { line: ShownTerm, reason: Reason },
    LineOfAnFcoeIsOpen = "line-of-an-fcoe-is-open" { undetermined: Box<Undetermined> },
    LineOfATcoeIsAnother = "line-of-a-tcoe-is-another" {
    LineOfATcoeIsOpen = "line-of-a-tcoe-is-open" {
    MatchOnNoDataType = "match-on-no-data-type" {
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    TcoeAtADataTypeWithoutIndices = "tcoe-at-a-data-type-without-indices" { data_type: NamedItem },
    TcoeOfAnOpenType = "tcoe-of-an-open-type" { undetermined: Box<Undetermined> },
    TcoeOfNoDataType = "tcoe-of-no-data-type" { actual: ShownTerm, reason: Reason },
    }
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ExpectedDataType`: something that only a data type, or an element of one, can be stands at another type.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in ExpectedDataType {
shaped! {
use super::clauses::Undetermined;
use super::matches::{Entry, HeadKind, Of, Valued};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording, matches_words};
}
}
}
}
