// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the operator parser finds, as data (`crate::matter::scope`; docs/elaborator/messages-as-data.md): one function for each refusal.
//!
//! EACH IS COLD AND OUT OF LINE, AND TAKES PLAIN ARGUMENTS: numbers, places, references to what lies in memory anyway. The climb recurses as deep as the operators nest, and how deep a text may
//! nest hangs on its functions' frames: a finding is built by value, and so are its words' temporaries, and a closure that captures something lies in the frame of the function that makes it. Each
//! gives a `Result` of whatever type its caller returns, so that the caller's frame needs no slot for the error ([`FResult`]); but `of_a_refused_open`, which only notes something, gives an `Option`.

use super::*;
use crate::matter::scope::{self as home, Finding};
use crate::matter::{Matter, NamePart, NamedItem};
use crate::message::Message;
use crate::scope::{name_part, operator_as_kept, operator_named};

/// What a function of the climb gives. A REFUSAL IS SHARED. [`Resolver::expr`] keeps each read's result in its memo, so a refusal at the far end of a chain is kept once for each level that it comes
/// up through; and a finding can be large: it can list every operator in scope that has some part. Copied at each level it cost the chain's length times that list, in room and in time
/// (`tests::fixity::long_operator_chains_are_linear`, the shape `refused`). It also keeps a result small, in frames that are paid once for each level.
pub(super) type FResult<T> = Result<T, Rc<FixityError>>;

/// `e`, as a function of the climb gives it.
fn shared<T>(e: FixityError) -> FResult<T> {
    Err(Rc::new(e))
}

/// A fixity as data.
fn declared(Fixity { assoc, level }: Fixity) -> home::Fixity {
    home::Fixity {
        assoc: match assoc {
            Assoc::Non => home::Assoc::Non,
            Assoc::Left => home::Assoc::Left,
            Assoc::Right => home::Assoc::Right,
        },
        level,
    }
}

/// The least level that an operand's own operator may have, where an operator was found to lie below it: so it is above 0.
fn least(min: i64) -> u64 {
    min.max(0) as u64
}

impl FixityError {
    /// The error of `finding`, found at `span`.
    fn of(span: Span, finding: Finding) -> FixityError {
        FixityError {
            span,
            message: Message::of(finding),
            kind: ScopeErrorKind::Scope,
        }
    }

    /// A part was tried as the first of operators for which no fixity is in scope, or more than one.
    #[cold]
    #[inline(never)]
    pub(crate) fn wants_a_fixity(&self) -> bool {
        matches!(self.message.matter(), Some(Matter::Scope(found)) if matches!(
            **found,
            Finding::NoFixityInScope { .. }
                | Finding::OperatorOfARefusedOpen { .. }
                | Finding::RecordOfAnOpenIsNotTold { .. }
                | Finding::FirstPartSharedButNotAFixity { .. }
                | Finding::FirstPartSharedButNotALevel { .. }
        ))
    }
}

impl<O: Operators> Resolver<'_, O> {
    fn operator(&self, op: OpId) -> NamedItem {
        operator_named(self.name(op))
    }

    /// The place of the next item, or the end of the sequence.
    fn here(&self) -> Span {
        self.peek()
            .map(|i| i.span(self.ast))
            .unwrap_or_else(|| self.end_span())
    }

    /// When [`Self::first_part_only`]: that part.
    fn only_part_read(wanting: &[Cand]) -> Option<NamePart> {
        if !Self::first_part_only(wanting) {
            return None;
        }
        match wanting.first()?.pat.first() {
            Some(PatElem::Part(first)) => Some(name_part(first)),
            _ => None,
        }
    }

    /// The next item, at `span`, is a name part that stands where an operand is to begin. `awaited`: it ends the hole that is being parsed.
    #[cold]
    #[inline(never)]
    pub(super) fn no_operand_before<T>(&self, span: Span, awaited: bool) -> FResult<T> {
        let part = self.peek_part().unwrap_or("");
        let finding = Finding::OperandMissingBeforeAPart {
            part: name_part(part),
            awaited,
        };
        shared(FixityError::of(span, finding))
    }

    #[cold]
    #[inline(never)]
    pub(super) fn no_operand_before_times<T>(&self, span: Span) -> FResult<T> {
        shared(FixityError::of(span, Finding::OperandMissingBeforeTimes))
    }

    #[cold]
    #[inline(never)]
    pub(super) fn no_operand_at_the_end<T>(&self) -> FResult<T> {
        shared(FixityError::of(
            self.end_span(),
            Finding::OperandMissingAtTheEnd,
        ))
    }

    /// The probe's cold path: record that the stack gave out at the item about to be read (or
    /// the sequence's end) and return the error to unwind with.
    #[cold]
    #[inline(never)]
    pub(super) fn too_deep<T>(&mut self) -> FResult<T> {
        let span = self
            .peek()
            .map(|i| i.span(self.ast))
            .unwrap_or(self.seq_span);
        let stack_mib = (self.stack.bytes() >> 20) as u64;
        let finding = crate::matter::resource_limit::Finding::OperatorsNestTooDeep { stack_mib };
        let e = FixityError {
            span,
            message: Message::of(finding),
            kind: ScopeErrorKind::ResourceLimit,
        };
        Err(self.gave_out.get_or_insert_with(|| Rc::new(e)).clone())
    }

    /// The next item, at `span`, cannot go on with the expression that was read.
    #[cold]
    #[inline(never)]
    pub(super) fn leftover<T>(&self, span: Span) -> FResult<T> {
        let finding = match self.peek() {
            Some(SeqItem::Part { text, .. }) => {
                let nud = self.t.starting_with(false, text).next().is_some();
                let operators = (self.t.with_part(text).into_iter())
                    .map(|id| self.operator(id))
                    .collect();
                let part = name_part(text);
                match nud {
                    true => Finding::ApplicationAsAnArgument { part, operators },
                    false => Finding::PartCannotStandHere { part, operators },
                }
            }
            Some(SeqItem::Section { op, .. }) => Finding::SectionAsAnArgument {
                operator: self.operator(*op),
            },
            Some(SeqItem::SigmaBinder(..)) => Finding::SigmaBinderAfterAnOperand,
            _ => Finding::CannotContinueTheExpression,
        };
        let mut refusal = FixityError::of(span, finding);
        if let ([.., SeqItem::Restrict(..)], Some(SeqItem::Operand(_))) =
            (&self.items[..self.pos], self.peek())
        {
            (refusal.message).advise_perhaps(home::A_SYSTEM_AS_AN_ARGUMENT);
        }
        shared(refusal)
    }

    /// `first` and `other` share the part at `span` as their first after a hole, and not a fixity.
    #[cold]
    #[inline(never)]
    pub(super) fn share_no_fixity<T>(&self, first: OpId, other: OpId, span: Span) -> FResult<T> {
        let in_scope = |op| {
            Box::new(home::OperatorInScope {
                operator: self.operator(op),
                fixity: self.fixity(op).map(declared),
            })
        };
        let finding = Finding::FirstPartSharedButNotAFixity {
            first: in_scope(first),
            other: in_scope(other),
        };
        shared(FixityError::of(span, finding))
    }

    /// If `op`, met at `span` with no fixity, is a name of an `open` line whose value was not typed: what the sequence is
    /// refused with ([`Resolver::met_refused`]).
    #[cold]
    #[inline(never)]
    pub(super) fn of_a_refused_open(&mut self, op: OpId, span: Span) -> Option<Rc<FixityError>> {
        let operator = || self.operator(op);
        let note = match self.t.info(op).declarable {
            Declarable::RefusedOpen => {
                let operator = operator();
                FixityError {
                    kind: ScopeErrorKind::NotChecked,
                    ..FixityError::of(span, Finding::OperatorOfARefusedOpen { operator })
                }
            }
            Declarable::OpenNotTold => {
                let operator = operator();
                FixityError::of(span, Finding::RecordOfAnOpenIsNotTold { operator })
            }
            _ => return None,
        };
        // (a refusal comes before a note)
        (self.met_refused)
            .take_if(|first| first.kind != note.kind && first.kind == ScopeErrorKind::NotChecked);
        Some(
            self.met_refused
                .get_or_insert_with(|| Rc::new(note))
                .clone(),
        )
    }

    /// [`Self::of_a_refused_open`] for each operator of which a part or a section stands in the sequence: the climb may have refused before it met one, or read its part as another operator's.
    #[cold]
    #[inline(never)]
    pub(super) fn notes_the_refused_opens(&mut self) {
        let mut asked = crate::hash::Set::<String>::new();
        for k in 0..self.items.len() {
            let (text, span) = match &self.items[k] {
                SeqItem::Part { text, span } => (text, *span),
                SeqItem::Section { op, span, .. } => match self.t.pattern(*op) {
                    [PatElem::Part(text), ..] | [_, PatElem::Part(text), ..] => (text, *span),
                    _ => continue,
                },
                _ => continue,
            };
            if !asked.insert(text.clone()) {
                continue;
            }
            for op in self.t.with_part(text) {
                let pattern = self.t.pattern(op);
                if [pattern.first(), pattern.last()].contains(&Some(&PatElem::Hole))
                    && self.fixity(op).is_none()
                {
                    self.of_a_refused_open(op, span);
                }
            }
        }
    }

    /// `op`, written as an operator at `span`, needs a fixity and has none.
    #[cold]
    #[inline(never)]
    pub(super) fn no_fixity<T>(&mut self, op: OpId, span: Span) -> FResult<T> {
        if let Some(note) = self.of_a_refused_open(op, span) {
            return Err(note);
