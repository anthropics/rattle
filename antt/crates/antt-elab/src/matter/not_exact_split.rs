// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NotExactSplit`: the clauses do not say which argument is matched first, or do not agree on how many there are. (What the compiler of matches finds; the matches specification, 18.3.)

use super::matches::{self, Clause, Of, PatPlace};
use super::{Worded, Wording, matches_words};

shaped! {
/// What is found.
pub enum Finding in NotExactSplit {
    /// The clauses of a function write different numbers of explicit patterns (the matches specification, 4.1).
    MatchClausesDifferInTheirNumberOfPatterns = "match-clauses-differ-in-their-number-of-patterns" {
        of: Box<Of>,
        /// each clause, with how many explicit patterns it writes
        clauses: Vec<Writes>,
    },
    /// At one place some clauses have a constructor pattern and others a tuple pattern (the matches specification, 4.5).
    MatchNotExactSplit = "match-not-exact-split" {
        of: Box<Of>,
        /// that place: an argument, or a place within its pattern
        place: Box<PatPlace>,
        /// the clauses that have a constructor pattern there
        with_a_constructor: Vec<Clause>,
        /// the clauses that have a variable or a blank there
        with_a_variable: Vec<Clause>,
        /// the clauses that have a tuple pattern there
        with_a_tuple: Vec<Clause>,
    },
}
}

shaped! {
/// How many explicit patterns a clause writes.
pub struct Writes {
    /// the clause
    pub clause: Clause,
    /// how many explicit patterns it writes
    pub patterns: u32,
}
}

/// "clause 2 has", "clauses 1, 3 have".
fn clauses_have(to: &mut Wording, clauses: &[Clause]) {
    these_clauses(to, clauses);
    to.words(if clauses.len() == 1 { " has" } else { " have" });
}

/// "clause 2", "clauses 1, 3".
fn these_clauses(to: &mut Wording, clauses: &[Clause]) {
    to.words(if clauses.len() == 1 {
        "clause "
    } else {
        "clauses "
