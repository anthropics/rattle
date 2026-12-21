// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedRecord`: something that only a record or a `×` type can have, or be taken apart as, stands at another type.

use super::clauses::{Undetermined, a_record_is_taken_apart_so, its_fields_are};
use super::matches::{Call, Entry, HeadKind, Of, Valued};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ExpectedRecord {
    /// Where the pattern has a tuple or a record, a recursive call passes something whose type is no record type with the pattern's field: so antt cannot go down into it, to see whether the call passes a part of the pattern (the
    /// matches specification, 11.8). The error's place is the call.
    MatchArgumentOfACallIsAtNoRecordType = "match-argument-of-a-call-is-at-no-record-type" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// what the call passes at that place, and its type
        value: Box<Valued>,
        /// the head form of that type
        head: HeadKind,
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        reason: Reason,
    },
    /// A record's pattern stands at a type that is no record type (the matches specification, 8.1, 4.7, 13.3). The fields are as of a tuple pattern's refusal.
    MatchRecordsPatternAtNoRecord = "match-records-pattern-at-no-record" { of: Box<Of>, matched: Option<Box<Entry>>, slot: Box<Valued>, head: HeadKind, reason: Reason },
    /// A tuple pattern stands at a type that is no `×` type: no record type at all, a declared record, or a record type with other labels (the matches specification, 8.1, 4.7, 13.3).
    MatchTuplePatternAtNoRecord = "match-tuple-pattern-at-no-record" {
        of: Box<Of>,
        /// the argument or the field at which the pattern stands, where that is a variable of the match
        matched: Option<Box<Entry>>,
        /// what stands at the pattern's place, with its type
        slot: Box<Valued>,
        /// the head form of that type
        head: HeadKind,
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        reason: Reason,
    },
    /// An `open` line opens a value that is of no record type, or of another than a front end says.
    OpenAtNoRecord = "open-at-no-record" {
        /// the declared record that a front end names for the value; a text names none
        opens: Option<NamedItem>,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A record opens a field whose type is no declared record.
    OpenedFieldOfNoDeclaredRecord = "opened-field-of-no-declared-record" { actual: ShownTerm, reason: Reason },
    /// A record's pattern binds at a type that is no record type.
    PatternOfARecordAtNoRecord = "pattern-of-a-record-at-no-record" { expected: ShownTerm, reason: Reason },
    /// `.k` projects from something whose type is not determined yet.
    PositionAtAnOpenType = "position-at-an-open-type" { asked: u32, undetermined: Box<Undetermined> },
    /// `.k` projects from something that is of no `×` type and no record type.
    PositionAtNoProduct = "position-at-no-product" { asked: u32, actual: ShownTerm, reason: Reason },
    /// `.f` projects from something whose type is not determined yet.
    ProjectionAtAnOpenType = "projection-at-an-open-type" { field: NamedItem, undetermined: Box<Undetermined> },
    /// `.f` projects from something that is of no record type.
    ProjectionAtNoRecord = "projection-at-no-record" { field: NamedItem, actual: ShownTerm, reason: Reason },
    /// `record { … }` is checked against a type that is not determined yet.
    RecordValueAtAnOpenType = "record-value-at-an-open-type" { undetermined: Box<Undetermined> },
    /// `record { … }` is checked against a type that is no record type.
    RecordValueAtNoRecordType = "record-value-at-no-record-type" {
        expected: ShownTerm,
        /// the type is a universe: a record TYPE may have been meant
        at_a_universe: bool,
        reason: Reason,
    },
    /// A tuple is checked against a declared record.
    TupleAtADeclaredRecord = "tuple-at-a-declared-record" { expected: ShownTerm, reason: Reason },
    /// A tuple is checked against a record type with no name whose fields have labels, `fields`.
    TupleAtALabeledRecord = "tuple-at-a-labeled-record" { expected: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    /// A tuple is checked against a type that is not determined yet.
    TupleAtAnOpenType = "tuple-at-an-open-type" { undetermined: Box<Undetermined> },
    /// A tuple is checked against a type that is no `×` type and no record type.
    /// `a_lambda_was_meant`: the first component is a λ, and the type a function or path type.
    TupleAtNoProduct = "tuple-at-no-product" { expected: ShownTerm, reason: Reason, a_lambda_was_meant: bool },
    /// A tuple pattern binds at a record type with no name whose fields have labels, `fields`.
    TuplePatternAtALabeledRecord = "tuple-pattern-at-a-labeled-record" { expected: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    /// A tuple pattern binds at a type that is no `×` type and no record type.
    TuplePatternAtNoProduct = "tuple-pattern-at-no-product" { expected: ShownTerm, reason: Reason },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchArgumentOfACallIsAtNoRecordType {
                call,
                value,
                head,
                reason,
                ..
            } => {
                to.words("where the pattern has a tuple or a record the call `")
                    .quoted(&call.written)
                    .words("` passes `")
                    .term(&value.value)
                    .words("`, and its type, `")
                    .term(&value.ty)
                    .words("`, is ")
                    .clause(head);
                if matches!(head, HeadKind::Record | HeadKind::DeclaredRecord) {
                    to.words(" that lacks a field of what the pattern takes apart: what the call passes before it gives it another type than it has in the clause");
                }
                to.clause(reason);
            }
            Finding::MatchTuplePatternAtNoRecord {
                slot, head, reason, ..
            }
            | Finding::MatchRecordsPatternAtNoRecord {
                slot, head, reason, ..
            } => {
                to.words(match self {
                    Finding::MatchTuplePatternAtNoRecord { .. } => "a tuple pattern",
                    _ => "a record's pattern",
                });
                to.words(" stands here, and the type of what it matches, `")
                    .term(&slot.ty)
                    .words("`, is ")
                    .clause(head);
                match head {
                    // (the type is stuck on a definition that does not unfold here: the reason clause says which definition to unfold)
                    HeadKind::Stuck if !reason.0.is_empty() => {
                        to.clause(reason);
                    }
                    HeadKind::Stuck => {
                        to.words(" (a type that does not compute yet is not waited for)")
                            .advice()
                            .words("match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper");
                    }
                    HeadKind::Data => {
                        to.advice()
                            .words("write a constructor pattern, a variable or `_` here");
                    }
                    // (its fields go by their labels, in whatever order it declares them; a tuple's parts go by their places)
                    HeadKind::DeclaredRecord => {
                        to.words(" (a tuple pattern matches a `×` type; a declared record's fields go by name)");
                        a_record_is_taken_apart_so(to);
                    }
                    HeadKind::Record => {
                        to.words(" whose fields are not `0`, `1`, … in this order (a tuple pattern matches a `×` type)");
                        a_record_is_taken_apart_so(to);
                    }
                    _ => {
                        to.advice().words("write a variable or `_` here");
                    }
                }
            }
            Finding::OpenAtNoRecord {
                opens,
                actual,
                reason,
            } => {
                match opens {
                    Some(record) => to
                        .words("this `open` takes a value of the record `")
                        .name(record)
                        .words("`, but this has type `"),
                    None => to.words("`open` takes a value of a record type, but this has type `"),
