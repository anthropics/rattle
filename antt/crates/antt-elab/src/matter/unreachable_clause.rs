





                                .clause(&**equation),
                                .words("` is ruled out by the index equation ")
                            .clause(&**case);
                            .term(&value.value)
                            .words("`)");
                            None => to.words("` is ruled out by its index equations"),
                            Some(equation) => to
                        "take case "
                        "take clause "
                        match by {
                        to.words("where its pattern has a constructor, the indices have already decided another value (`")
                        to.words(if an_elim { "`" } else { "its case `" })
                        };
                    .advice()
                    .number(u64::from(clause.number))
                    .number(u64::from(clause.number))
                    .number(u64::from(clause.number))
                    .number(u64::from(clause.number))
                    .words(" can never apply: ");
                    .words(" can never apply: those above it take every value that it matches")
                    .words(" out");
                    .words(" out");
                    .words("take ")
                    .words(if an_elim {
                    .words(one)
                    _ => "clause ",
                    Form::LocalElim => "case ",
                    RuledOut::Decided { value } => {
                    RuledOut::Refuted { by } => {
                    }
                    }
                    } else {
                    })
                case,
                clause,
                let an_elim = matches!(of.written_as, Form::LocalElim);
                let one = match of.written_as {
                match ruled_out {
                of,
                ruled_out,
                to.advice()
                to.words(if an_elim { "case " } else { "clause " })
                to.words(one)
                }
                };
            Finding::MatchClauseCoversNothing { of, clause } => {
            Finding::MatchUnreachableClause {
            Finding::MatchUnreachableClause { of, .. }
            | Finding::MatchClauseCoversNothing { of, .. } => Some(of),
            }
            }
            } => {
        /// its case, as a clause's left-hand side
        /// the clause, or the case of an `elim`
        /// the clause, or the case of an `elim`
        /// why it can never apply
        case: Box<Skeleton>,
        clause: Box<Clause>,
        clause: Box<Clause>,
        match self {
        match self {
        of: Box<Of>,
        of: Box<Of>,
        ruled_out: RuledOut,
        }
        }
    /// 4.9).
    /// A clause, or a case of an `elim`, can never apply: the index equations of its case refute it, or they have decided another value where its pattern has a constructor (the matches specification,
    /// A clause, or a case of an `elim`, has a name or a blank where one above it has a constructor, and those above it leave it no case (the matches specification, 4.9).
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    /// the index equations of its case refute it; `by`: the equation that the last step refuted, where that is known
    /// where its pattern has a constructor, the index equations have decided this value, which is another
    Decided { value: Box<Valued> },
    fn word(&self, to: &mut Wording) {
    MatchClauseCoversNothing = "match-clause-covers-nothing" {
    MatchUnreachableClause = "match-unreachable-clause" {
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    Refuted { by: Option<Box<Equation>> },
    }
    }
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `UnreachableClause`: a clause answers for no case, as the compiler of matches finds (the matches specification, 18.3).
/// What is found.
/// Why a clause can never apply.
impl Finding {
impl Worded for Finding {
pub enum Finding in UnreachableClause {
pub enum RuledOut {
shaped! {
shaped! {
use super::matches::{Clause, Equation, Form, Of, Skeleton, Valued};
use super::{Worded, Wording};
}
}
}
}
}
}
