



































                    && self.fixity(op).is_none()
                    ..FixityError::of(span, Finding::OperatorOfARefusedOpen { operator })
                    .collect();
                    .map(|id| self.operator(id))
                    [PatElem::Part(text), ..] | [_, PatElem::Part(text), ..] => (text, *span),
                    _ => continue,
                    false => Finding::PartCannotStandHere { part, operators },
                    kind: ScopeErrorKind::NotChecked,
                    self.of_a_refused_open(op, span);
                    true => Finding::ApplicationAsAnArgument { part, operators },
                "if `{part}` is meant as a part of `{other}`, put the operand before it in parentheses"
                && !ended_by.iter().any(|part| part.text() == s)
                .clone(),
                .get_or_insert_with(|| Rc::new(note))
                _ => continue,
                break;
                continue;
                Declarable::Declaration => home::FixityCouldBeDeclared::WhereItIsDeclared,
                Declarable::Import => home::FixityCouldBeDeclared::InTheModuleThatDeclaresIt,
                Declarable::ModuleBlock => home::FixityCouldBeDeclared::InItsModuleBlock,
                Declarable::Nowhere => home::FixityCouldBeDeclared::Nowhere,
                Declarable::Opened => home::FixityCouldBeDeclared::InTheBlockOfTheOpenLine,
                Declarable::RecordBody => home::FixityCouldBeDeclared::AmongTheFields,
                Declarable::RefusedOpen | Declarable::OpenNotTold => unreachable!("taken above"),
                ended_by.push(name_part(s));
                fixity: self.fixity(op).map(declared),
                FixityError {
                FixityError::of(span, Finding::RecordOfAnOpenIsNotTold { operator })
                if [pattern.first(), pattern.last()].contains(&Some(&PatElem::Hole))
                let nud = self.t.starting_with(false, text).next().is_some();
                let operator = operator();
                let operator = operator();
                let operators = (self.t.with_part(text).into_iter())
                let part = name_part(text);
                let pattern = self.t.pattern(op);
                match nud {
                operator: self.operator(*op),
                operator: self.operator(op),
                SeqItem::Part { text, span } => (text, *span),
                SeqItem::Section { op, span, .. } => match self.t.pattern(*op) {
                {
                | Finding::FirstPartSharedButNotAFixity { .. }
                | Finding::FirstPartSharedButNotALevel { .. }
                | Finding::OperatorOfARefusedOpen { .. }
                | Finding::RecordOfAnOpenIsNotTold { .. }
                }
                }
                }
                },
            (&self.items[..self.pos], self.peek())
            (refusal.message).advise_perhaps(home::A_SYSTEM_AS_AN_ARGUMENT);
            ));
            **found,
            .map(|i| i.span(self.ast))
            .map(|i| i.span(self.ast))
            .peek()
            .take_if(|first| first.kind != note.kind && first.kind == ScopeErrorKind::NotChecked);
            .unwrap_or(self.seq_span);
            .unwrap_or_else(|| self.end_span())
            // its own next part standing there means the operator was meant, not a variable
            [PatElem::Hole, first, ..] if *first == it => self.fixity(*op).is_some(),
            _ => Finding::CannotContinueTheExpression,
            _ => None,
            _ => return None,
            Assoc::Left => home::Assoc::Left,
            Assoc::Non => home::Assoc::Non,
            Assoc::Right => home::Assoc::Right,
            at_the_end,
            awaited,
            before = rest;
            before: before.map(name_part),
            begun: longer.iter().map(|c| self.operator(c.op)).collect(),
            Box::new(home::OperatorInScope {
            candidates: fitting.iter().map(|c| self.operator(c.op)).collect(),
            could_be_declared: match declarable {
            Declarable::OpenNotTold => {
            Declarable::RefusedOpen => {
            earlier: declared(earlier),
            ended_by,
            expected: stop_parts.iter().map(|s| name_part(s)).collect(),
            Finding::NoFixityInScope { .. }
            Finding::OperandMissingAtTheEnd,
            Finding::SomethingAfterTheBodyOfASigmaType,
            first: Box::new(self.operator(first)),
            first: in_scope(first),
            first_level,
            fixity: declared(fixity),
            FollowsATerm::Braces => Finding::BracesBeginAnOperand,
            FollowsATerm::Restriction => Finding::RestrictionBeginsAnOperand,
            for op in self.t.with_part(text) {
            if !asked.insert(text.clone()) {
            if let Some(PatElem::Part(s)) = c.pat.get(c.at + 1)
            kind: ScopeErrorKind::ResourceLimit,
            kind: ScopeErrorKind::Scope,
            later: declared(later),
            least_level: least(min),
            least_level: least(min),
            least_level: least(min),
            let (ops, it) = with(text);
            let (text, span) = match &self.items[k] {
            let [.., PatElem::Hole, _] = patterns.find(|its| its.last() == Some(&it))? else {
            let [part, other] = [part, self.name(other)].map(crate::names::shown);
            let mut patterns = ops.iter().map(|op| self.t.pattern(*op));
            level,
            level,
            level_on_the_left: on_the_left,
            message: Message::of(finding),
            message: Message::of(finding),
            only_part_read: Self::only_part_read(longer),
            only_part_read: Self::only_part_read(wanting).filter(|_| !self.at_stop()),
            operator: operator_as_kept(self.name(op)),
            operator: self.operator(op),
            operator: self.operator(op),
            operator: self.operator(op),
            operator: self.operator(op),
            operators: wanting.iter().map(|c| self.operator(c.op)).collect(),
            other: Box::new(self.operator(other)),
            other: in_scope(other),
            other_level,
            part: name_part(part),
            pattern => open && pattern[1..].contains(&it),
            refusal.message.advise_perhaps(format!(
            return Err(note);
            return None;
            return None;
            self.end_span(),
            self.here(),
            self.met_refused
            Some(PatElem::Part(first)) => Some(name_part(first)),
            Some(SeqItem::Part { text, .. }) => {
            Some(SeqItem::Section { op, .. }) => Finding::SectionAsAnArgument {
            Some(SeqItem::SigmaBinder(..)) => Finding::SigmaBinderAfterAnOperand,
            span,
            span,
            {
            }
            }
            }
            }
            }
            }
            })
            },
            },
            };
            };
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (first, other): (OpId, OpId),
        (first_level, other_level): (u32, u32),
        (self.met_refused)
        )
        ))
        ))
        ))
        // (a part that ends a place has an operand before it in its turn)
        // (a refusal comes before a note)
        assoc: match assoc {
        earlier: Fixity,
        Err(self.gave_out.get_or_insert_with(|| Rc::new(e)).clone())
        fixity: Fixity,
        FixityError {
        for c in wanting {
        for k in 0..self.items.len() {
        if !Self::first_part_only(wanting) {
        if let ([.., SeqItem::Restrict(..)], Some(SeqItem::Operand(_))) =
        if let [] | [.., SeqItem::Times(_) | SeqItem::SigmaBinder(..)] = before {
        if let Some((part, other)) = self.may_go_on_instead() {
        if let Some(note) = self.of_a_refused_open(op, span) {
        later: Fixity,
        let ((ops, it), open) = (with(part), self.stops.iter().flatten().any(|p| p == part));
        let at_the_end = self.peek().is_none();
        let before = self.peek_part().filter(|_| stray);
        let declarable = self.t.info(op).declarable;
        let e = FixityError {
        let finding = crate::matter::resource_limit::Finding::OperatorsNestTooDeep { stack_mib };
        let finding = Finding::AmbiguousOperator {
        let finding = Finding::ArgumentPlaceOfAnOperatorIsEmpty {
        let finding = Finding::FirstPartSharedButNotAFixity {
        let finding = Finding::FirstPartSharedButNotALevel {
        let finding = Finding::LeftBindsLooser {
        let finding = Finding::LooserPrefixAsAnOperand {
        let finding = Finding::LooserSectionAsAnOperand {
        let finding = Finding::NoFixityInScope {
        let finding = Finding::OneLevelSideBySide {
        let finding = Finding::OperandMissingBeforeAPart {
        let finding = Finding::PartExpectedToContinue {
        let finding = Finding::SectionFillsAnInnerPlace {
        let finding = Finding::SectionNeedsAnOperandOnItsLeft {
        let finding = Finding::SigmaTypeAsATighterOperand {
        let finding = match self.peek() {
        let finding = match what {
        let in_scope = |op| {
        let mut asked = crate::hash::Set::<String>::new();
        let mut before = &self.items[..self.pos];
        let mut ended_by: Vec<NamePart> = Vec::new();
        let mut refusal = FixityError::of(span, finding);
        let mut refusal = FixityError::of(span, finding);
        let note = match self.t.info(op).declarable {
        let operator = || self.operator(op);
        let other = ops.into_iter().find(|op| match self.t.pattern(*op) {
        let part = self.peek_part().unwrap_or("");
        let part = self.peek_part()?;
        let span = self
        let stack_mib = (self.stack.bytes() >> 20) as u64;
        let with = |part: &str| (self.t.with_part(part), PatElem::Part(part.into()));
        level,
        level: u32,
        level: u32,
        match wanting.first()?.pat.first() {
        matches!(self.message.matter(), Some(Matter::Scope(found)) if matches!(
        min: i64,
        min: i64,
        on_the_left: u32,
        op: OpId,
        op: OpId,
        op: OpId,
        operator_named(self.name(op))
        self.peek()
        shared(FixityError::of(
        shared(FixityError::of(
        shared(FixityError::of(self.here(), finding))
        shared(FixityError::of(self.here(), finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, finding))
        shared(FixityError::of(span, Finding::NoOperatorMatches))
        shared(FixityError::of(span, Finding::OperandMissingBeforeTimes))
        shared(refusal)
        shared(refusal)
        Some(
        Some((part, other?))
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        while let [rest @ .., SeqItem::Part { text, .. }] = before {
        {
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
        });
        },
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> FResult<T> {
    ) -> FResult<T> {
    ) -> FResult<T> {
    ) -> FResult<T> {
    ) -> FResult<T> {
    ) -> FResult<T> {
    /// [`Self::looser_prefix_as_an_operand`] of a section of `op`.
    /// [`Self::of_a_refused_open`] for each operator of which a part or a section stands in the sequence: the climb may have refused before it met one, or read its part as another operator's.
    /// `(x : A) ×` at `span` begins an operand that takes no operator below the level `min`.
    /// `first` and `other` share the part at `span` as their first after a hole, and not a fixity.
    /// `op`, written as an operator at `span`, needs a fixity and has none.
    /// A part was tried as the first of operators for which no fixity is in scope, or more than one.
    /// After an argument of the operators `longer`, none of `stop_parts`, with which they go on, stands next.
    /// Each of `fitting` is complete, and fits what follows.
    /// If `op`, met at `span` with no fixity, is a name of an `open` line whose value was not typed: what the sequence is
    /// refused with ([`Resolver::met_refused`]).
    /// Something follows the body of a Σ type: the next item.
    /// The argument place of the operators `wanting` (each with `at` on that hole) is empty. `stray`: the next item is a part that begins no operand and wants one before it.
    /// The error of `finding`, found at `span`.
    /// The item at `span`, which follows a term and begins none, stands where an operand is to begin.
    /// The next item, at `span`, cannot go on with the expression that was read.
    /// The next item, at `span`, is a name part that stands where an operand is to begin. `awaited`: it ends the hole that is being parsed.
    /// The next item, if it is a part behind an operand, and an operator that it could continue: one that begins there and has a fixity, or one that is open.
    /// The operator at `span`, of fixity `fixity`, cannot take what stands on its left, whose loosest operator has the level `on_the_left`.
    /// The operator at `span`, of fixity `later`, cannot stand beside one of fixity `earlier`.
    /// The place of the next item, or the end of the sequence.
    /// The prefix operator `op`, of level `level`, begins an operand at `span` that takes no operator below the level `min`.
    /// The prefix operators `first` and `other` share the part at `span` as their first, and have the levels `levels`.
    /// The probe's cold path: record that the stack gave out at the item about to be read (or
    /// the sequence's end) and return the error to unwind with.
    /// When [`Self::first_part_only`]: that part.
    Braces,
    Err(Rc::new(e))
    fn here(&self) -> Span {
    fn may_go_on_instead(&self) -> Option<(&str, OpId)> {
    fn of(span: Span, finding: Finding) -> FixityError {
    fn only_part_read(wanting: &[Cand]) -> Option<NamePart> {
    fn operator(&self, op: OpId) -> NamedItem {
    home::Fixity {
    min.max(0) as u64
    pub(crate) fn wants_a_fixity(&self) -> bool {
    pub(super) fn ambiguous<T>(&self, span: Span, fitting: &[&Cand]) -> FResult<T> {
    pub(super) fn empty_place<T>(&self, wanting: &[Cand], stray: bool) -> FResult<T> {
    pub(super) fn follows_nothing<T>(&self, span: Span, what: FollowsATerm) -> FResult<T> {
    pub(super) fn left_binds_looser<T>(
    pub(super) fn leftover<T>(&self, span: Span) -> FResult<T> {
    pub(super) fn looser_prefix_as_an_operand<T>(
    pub(super) fn looser_section_as_an_operand<T>(
    pub(super) fn no_fixity<T>(&mut self, op: OpId, span: Span) -> FResult<T> {
    pub(super) fn no_operand_at_the_end<T>(&self) -> FResult<T> {
    pub(super) fn no_operand_before<T>(&self, span: Span, awaited: bool) -> FResult<T> {
    pub(super) fn no_operand_before_times<T>(&self, span: Span) -> FResult<T> {
    pub(super) fn no_operator_matches<T>(&self, span: Span) -> FResult<T> {
    pub(super) fn notes_the_refused_opens(&mut self) {
    pub(super) fn of_a_refused_open(&mut self, op: OpId, span: Span) -> Option<Rc<FixityError>> {
    pub(super) fn one_level_side_by_side<T>(
    pub(super) fn part_expected<T>(&self, stop_parts: &[String], longer: &[Cand]) -> FResult<T> {
    pub(super) fn section_fills_an_inner_place<T>(&self, span: Span, op: OpId) -> FResult<T> {
    pub(super) fn section_needs_an_operand_on_its_left<T>(
    pub(super) fn share_no_fixity<T>(&self, first: OpId, other: OpId, span: Span) -> FResult<T> {
    pub(super) fn share_no_level<T>(
    pub(super) fn sigma_type_as_a_tighter_operand<T>(&self, span: Span, min: i64) -> FResult<T> {
    pub(super) fn something_after_the_body_of_a_sigma_type<T>(&self) -> FResult<T> {
    pub(super) fn too_deep<T>(&mut self) -> FResult<T> {
    Restriction,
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
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! EACH IS COLD AND OUT OF LINE, AND TAKES PLAIN ARGUMENTS: numbers, places, references to what lies in memory anyway. The climb recurses as deep as the operators nest, and how deep a text may
//! gives a `Result` of whatever type its caller returns, so that the caller's frame needs no slot for the error ([`FResult`]); but `of_a_refused_open`, which only notes something, gives an `Option`.
//! nest hangs on its functions' frames: a finding is built by value, and so are its words' temporaries, and a closure that captures something lies in the frame of the function that makes it. Each
//! What the operator parser finds, as data (`crate::matter::scope`; docs/elaborator/messages-as-data.md): one function for each refusal.
/// (`tests::fixity::long_operator_chains_are_linear`, the shape `refused`). It also keeps a result small, in frames that are paid once for each level.
/// `e`, as a function of the climb gives it.
/// A fixity as data.
/// An item of a sequence that follows a term.
/// The least level that an operand's own operator may have, where an operator was found to lie below it: so it is above 0.
/// up through; and a finding can be large: it can list every operator in scope that has some part. Copied at each level it cost the chain's length times that list, in room and in time
/// What a function of the climb gives. A REFUSAL IS SHARED. [`Resolver::expr`] keeps each read's result in its memo, so a refusal at the far end of a chain is kept once for each level that it comes
fn declared(Fixity { assoc, level }: Fixity) -> home::Fixity {
fn least(min: i64) -> u64 {
fn shared<T>(e: FixityError) -> FResult<T> {
impl FixityError {
impl<O: Operators> Resolver<'_, O> {
pub(super) enum FollowsATerm {
pub(super) type FResult<T> = Result<T, Rc<FixityError>>;
use crate::matter::scope::{self as home, Finding};
use crate::matter::{Matter, NamePart, NamedItem};
use crate::message::Message;
use crate::scope::{name_part, operator_as_kept, operator_named};
use super::*;
}
}
}
}
}
}
