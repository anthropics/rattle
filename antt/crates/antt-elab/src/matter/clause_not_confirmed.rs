




                clause, compared, ..
                to.words("clause ").number(u64::from(clause.number)).words(" does not hold by computation of the function that was compiled from the clauses: its two sides are ").clause(&**compared).clause(&compared.reason);
            Finding::MatchClauseDoesNotHoldByComputation {
            Finding::MatchClauseDoesNotHoldByComputation { of, .. } => Some(of),
            }
            } => {
        /// the clause's two sides: the function at the clause's patterns, and the body
        /// the clause, or the case of an `elim`
        /// the variables over which the clause is stated
        clause: Box<Clause>,
        compared: Box<ComparedAt>,
        match self {
        match self {
        of: Box<Of>,
        over: Vec<Entry>,
        }
        }
    /// A clause, read as an equation, does not hold by computation of the function that was compiled from the clauses: its two sides do not convert (the matches specification, 13.7).
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    fn word(&self, to: &mut Wording) {
    MatchClauseDoesNotHoldByComputation = "match-clause-does-not-hold-by-computation" {
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    }
    }
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ClauseNotConfirmed`: the compiled function does not satisfy a clause as it is written, as found by the compiler of matches (the matches specification, 18.3).
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in ClauseNotConfirmed {
shaped! {
use super::matches::{Clause, ComparedAt, Entry, Of};
use super::{Worded, Wording};
}
}
}
}
