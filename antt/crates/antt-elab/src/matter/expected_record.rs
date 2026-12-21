




                            .advice()
                            .words("match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper");
                            .words("write a constructor pattern, a variable or `_` here");
                        "a comma ends a λ: if a tuple under it is meant, write `λ x. (a, b)`",
                        .name(record)
                        .words("`, but this has type `"),
                        .words("this `open` takes a value of the record `")
                        a_record_is_taken_apart_so(to);
                        a_record_is_taken_apart_so(to);
                        to.advice()
                        to.advice().words("write a variable or `_` here");
                        to.clause(reason);
                        to.words(" ").name(field).words(" = …");
                        to.words(" (a tuple pattern matches a `×` type; a declared record's fields go by name)");
                        to.words(" (a type that does not compute yet is not waited for)")
                        to.words(" whose fields are not `0`, `1`, … in this order (a tuple pattern matches a `×` type)");
                    "` a type (annotate its binder, `λ (r : …). …`, or bind it with a typed `let`)",
                    "` projects from a `×` type or a record, but this has a type not yet determined here",
                    );
                    .clause(head);
                    .clause(head);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .clause(reason);
                    .list(fields, ";", |to, field| {
                    .name(field)
                    .name(field)
                    .number(u64::from(*asked))
                    .number(u64::from(*asked))
                    .quoted(&call.written)
                    .term(&slot.ty)
                    .term(&value.ty)
                    .term(&value.value)
                    .term(actual)
                    .term(actual)
                    .term(actual)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .term(expected)
                    .words("` a type (annotate its binder, `λ (r : …). …`, or bind it with a typed `let`)");
                    .words("` is a declared record, built with `record { … }`, not a tuple")
                    .words("` is built with `record {")
                    .words("` is not one")
                    .words("` passes `")
                    .words("` projects from a `×` type or a record, but this has type `")
                    .words("` projects from a record, but this has a type not yet determined here");
                    .words("` projects from a record, but this has type `")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`")
                    .words("`");
                    .words("`, and its type, `")
                    .words("`, is ")
                    .words("`, is ")
                    .words("`, not as a tuple: a tuple has the fields `0`, `1`, …, two or more")
                    .words("`, which is not a `×` type")
                    .words("`, which is not a record type");
                    .words(if fields.is_empty() { "}" } else { " }" })
                    // (its fields go by their labels, in whatever order it declares them; a tuple's parts go by their places)
                    // (the type is stuck on a definition that does not unfold here: the reason clause says which definition to unfold)
                    _ => "a record's pattern",
                    _ => {
                    Finding::MatchTuplePatternAtNoRecord { .. } => "a tuple pattern",
                    HeadKind::Data => {
                    HeadKind::DeclaredRecord => {
                    HeadKind::Record => {
                    HeadKind::Stuck => {
                    HeadKind::Stuck if !reason.0.is_empty() => {
                    None => to.words("`open` takes a value of a record type, but this has type `"),
                    Some(record) => to
                    to.advice().words(
                    to.words(" (a record TYPE has a `:` in each field, `record { x : A }`)");
                    to.words(" that lacks a field of what the pattern takes apart: what the call passes before it gives it another type than it has in the clause");
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                );
                );
                ..
                a_lambda_was_meant,
                a_record_is_taken_apart_so(to);
                actual,
                actual,
                actual,
                asked,
                asked,
                at_a_universe,
                call,
                expected,
                expected,
                expected,
                expected,
                field,
                field,
                fields,
                fields,
                head,
                if *a_lambda_was_meant {
                if *at_a_universe {
                if matches!(head, HeadKind::Record | HeadKind::DeclaredRecord) {
                its_fields_are(to, fields, None);
                match head {
                match opens {
                opens,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                reason,
                slot, head, reason, ..
                slot, head, reason, ..
                to.clause(reason);
                to.clause(reason);
                to.clause(reason);
                to.term(actual).words("`").clause(reason);
                to.words(" stands here, and the type of what it matches, `")
                to.words("`")
                to.words("`.")
                to.words("`.")
                to.words("`.")
                to.words("`.").number(u64::from(*asked)).words(
                to.words("`record { … }` is checked against `")
                to.words("`record { … }` is checked against a type not yet determined here");
                to.words("a field can be opened if its type is a declared record, and `")
                to.words("a record's pattern takes apart a record, but this binds a `")
                to.words("a tuple is checked against `")
                to.words("a tuple is checked against a type not yet determined here");
                to.words("a tuple pattern takes apart a `×` type, but this binds a `")
                to.words("a tuple pattern takes apart a `×` type, whose fields are `0`, `1`, …, but this binds a `")
                to.words("a value of `")
                to.words("give the term before `.")
                to.words("give the term before `.").name(field).words(
                to.words("put it under a typed `let`");
                to.words("put the tuple under a typed `let`");
                to.words("where the pattern has a tuple or a record the call `")
                to.words(match self {
                undetermined,
                undetermined,
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                value,
                }
                }
                }
                }
                });
                };
            _ => None,
            Finding::MatchArgumentOfACallIsAtNoRecordType {
            Finding::MatchArgumentOfACallIsAtNoRecordType { of, .. }
            Finding::MatchTuplePatternAtNoRecord {
            Finding::OpenAtNoRecord {
            Finding::OpenedFieldOfNoDeclaredRecord { actual, reason } => {
            Finding::PatternOfARecordAtNoRecord { expected, reason } => {
            Finding::PositionAtAnOpenType {
            Finding::PositionAtNoProduct {
            Finding::ProjectionAtAnOpenType {
            Finding::ProjectionAtNoRecord {
            Finding::RecordValueAtAnOpenType { undetermined } => {
            Finding::RecordValueAtNoRecordType {
            Finding::TupleAtADeclaredRecord { expected, reason } => {
            Finding::TupleAtALabeledRecord {
            Finding::TupleAtAnOpenType { undetermined } => {
            Finding::TupleAtNoProduct {
            Finding::TuplePatternAtALabeledRecord {
            Finding::TuplePatternAtNoProduct { expected, reason } => {
            | Finding::MatchRecordsPatternAtNoRecord {
            | Finding::MatchRecordsPatternAtNoRecord { of, .. } => Some(of),
            | Finding::MatchTuplePatternAtNoRecord { of, .. }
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
        /// the argument or the field at which the pattern stands, where that is a variable of the match
        /// the declared record that a front end names for the value; a text names none
        /// the head form of that type
        /// the head form of that type
        /// the recursive call
        /// the type is a universe: a record TYPE may have been meant
        /// what stands at the pattern's place, with its type
        /// what the call passes at that place, and its type
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        actual: ShownTerm,
        at_a_universe: bool,
        call: Box<Call>,
        expected: ShownTerm,
        head: HeadKind,
        head: HeadKind,
        match self {
        match self {
        matched: Option<Box<Entry>>,
        of: Box<Of>,
        of: Box<Of>,
        opens: Option<NamedItem>,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        reason: Reason,
        slot: Box<Valued>,
        value: Box<Valued>,
        }
        }
    /// `.f` projects from something that is of no record type.
    /// `.f` projects from something whose type is not determined yet.
    /// `.k` projects from something that is of no `×` type and no record type.
    /// `.k` projects from something whose type is not determined yet.
    /// `a_lambda_was_meant`: the first component is a λ, and the type a function or path type.
    /// `record { … }` is checked against a type that is no record type.
    /// `record { … }` is checked against a type that is not determined yet.
    /// A record opens a field whose type is no declared record.
    /// A record's pattern binds at a type that is no record type.
    /// A record's pattern stands at a type that is no record type (the matches specification, 8.1, 4.7, 13.3). The fields are as of a tuple pattern's refusal.
    /// A tuple is checked against a declared record.
    /// A tuple is checked against a record type with no name whose fields have labels, `fields`.
    /// A tuple is checked against a type that is no `×` type and no record type.
    /// A tuple is checked against a type that is not determined yet.
    /// A tuple pattern binds at a record type with no name whose fields have labels, `fields`.
    /// A tuple pattern binds at a type that is no `×` type and no record type.
    /// A tuple pattern stands at a type that is no `×` type: no record type at all, a declared record, or a record type with other labels (the matches specification, 8.1, 4.7, 13.3).
    /// An `open` line opens a value that is of no record type, or of another than a front end says.
    /// matches specification, 11.8). The error's place is the call.
    /// Of which match it is a refusal, if it is one of the compiler of matches' ([`super::Matter::of_a_match`]).
    /// Where the pattern has a tuple or a record, a recursive call passes something whose type is no record type with the pattern's field: so antt cannot go down into it, to see whether the call passes a part of the pattern (the
    fn word(&self, to: &mut Wording) {
    MatchArgumentOfACallIsAtNoRecordType = "match-argument-of-a-call-is-at-no-record-type" {
    MatchRecordsPatternAtNoRecord = "match-records-pattern-at-no-record" { of: Box<Of>, matched: Option<Box<Entry>>, slot: Box<Valued>, head: HeadKind, reason: Reason },
    MatchTuplePatternAtNoRecord = "match-tuple-pattern-at-no-record" {
    OpenAtNoRecord = "open-at-no-record" {
    OpenedFieldOfNoDeclaredRecord = "opened-field-of-no-declared-record" { actual: ShownTerm, reason: Reason },
    PatternOfARecordAtNoRecord = "pattern-of-a-record-at-no-record" { expected: ShownTerm, reason: Reason },
    PositionAtAnOpenType = "position-at-an-open-type" { asked: u32, undetermined: Box<Undetermined> },
    PositionAtNoProduct = "position-at-no-product" { asked: u32, actual: ShownTerm, reason: Reason },
    ProjectionAtAnOpenType = "projection-at-an-open-type" { field: NamedItem, undetermined: Box<Undetermined> },
    ProjectionAtNoRecord = "projection-at-no-record" { field: NamedItem, actual: ShownTerm, reason: Reason },
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    RecordValueAtAnOpenType = "record-value-at-an-open-type" { undetermined: Box<Undetermined> },
    RecordValueAtNoRecordType = "record-value-at-no-record-type" {
    TupleAtADeclaredRecord = "tuple-at-a-declared-record" { expected: ShownTerm, reason: Reason },
    TupleAtALabeledRecord = "tuple-at-a-labeled-record" { expected: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    TupleAtAnOpenType = "tuple-at-an-open-type" { undetermined: Box<Undetermined> },
    TupleAtNoProduct = "tuple-at-no-product" { expected: ShownTerm, reason: Reason, a_lambda_was_meant: bool },
    TuplePatternAtALabeledRecord = "tuple-pattern-at-a-labeled-record" { expected: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    TuplePatternAtNoProduct = "tuple-pattern-at-no-product" { expected: ShownTerm, reason: Reason },
    }
    }
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ExpectedRecord`: something that only a record or a `×` type can have, or be taken apart as, stands at another type.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in ExpectedRecord {
shaped! {
use super::clauses::{Undetermined, a_record_is_taken_apart_so, its_fields_are};
use super::matches::{Call, Entry, HeadKind, Of, Valued};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};
}
}
}
}
