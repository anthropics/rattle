// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ClauseNotConfirmed`: the compiled function does not satisfy a clause as it is written, as found by the compiler of matches (the matches specification, 18.3).

use super::matches::{Clause, ComparedAt, Entry, Of};
use super::{Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ClauseNotConfirmed {
    /// A clause, read as an equation, does not hold by computation of the function that was compiled from the clauses: its two sides do not convert (the matches specification, 13.7).
    MatchClauseDoesNotHoldByComputation = "match-clause-does-not-hold-by-computation" {
        of: Box<Of>,
        /// the clause, or the case of an `elim`
        clause: Box<Clause>,
        /// the variables over which the clause is stated
        over: Vec<Entry>,
        /// the clause's two sides: the function at the clause's patterns, and the body
        compared: Box<ComparedAt>,
    },
}
