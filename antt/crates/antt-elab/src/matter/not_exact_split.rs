







                        to.number(u64::from(one.patterns));
                    .advice()
                    .list(clauses, ", ", |to, one| {
                    .words(")")
                    .words("write the kind of pattern that the type at ");
                    .words("write the same number in every clause; a constructor with arguments is one pattern, in parentheses, `f (suc n)`");
                    })
                ..
                clauses_have(to, with_a_constructor);
                clauses_have(to, with_a_tuple);
                matches::in_the_case(to, of);
                matches_words::the_place(to, place.argument, &place.path);
                matches_words::the_place(to, place.argument, &place.path);
                of,
                place,
                these_clauses(to, with_a_constructor);
                these_clauses(to, with_a_tuple);
                to.advice()
                to.words(" ");
                to.words(" a constructor and ");
                to.words(" a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type)");
                to.words(" or in ");
                to.words(" takes, in ");
                to.words("no argument can be matched first here: at ");
                to.words("the clauses have different numbers of patterns (")
                with_a_constructor,
                with_a_tuple,
            Finding::MatchClausesDifferInTheirNumberOfPatterns { clauses, .. } => {
            Finding::MatchClausesDifferInTheirNumberOfPatterns { of, .. }
            Finding::MatchNotExactSplit {
            | Finding::MatchNotExactSplit { of, .. } => Some(of),
            }
            }
            } => {
        "clause "
        "clauses "
        /// each clause, with how many explicit patterns it writes
        /// that place: an argument, or a place within its pattern
        /// the clauses that have a constructor pattern there
        /// the clauses that have a tuple pattern there
        /// the clauses that have a variable or a blank there
        clauses: Vec<Writes>,
        match self {
        match self {
        of: Box<Of>,
        of: Box<Of>,
        place: Box<PatPlace>,
        to.number(u64::from(c.number));
        with_a_constructor: Vec<Clause>,
        with_a_tuple: Vec<Clause>,
        with_a_variable: Vec<Clause>,
        }
        }
    .list(clauses, ", ", |to, c| {
    /// At one place some clauses have a constructor pattern and others a tuple pattern (the matches specification, 4.5).
    /// how many explicit patterns it writes
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    /// the clause
    /// The clauses of a function write different numbers of explicit patterns (the matches specification, 4.1).
    fn word(&self, to: &mut Wording) {
    MatchClausesDifferInTheirNumberOfPatterns = "match-clauses-differ-in-their-number-of-patterns" {
    MatchNotExactSplit = "match-not-exact-split" {
    pub clause: Clause,
    pub patterns: u32,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    these_clauses(to, clauses);
    to.words(if clauses.len() == 1 {
    to.words(if clauses.len() == 1 { " has" } else { " have" });
    }
    }
    } else {
    })
    });
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NotExactSplit`: the clauses do not say which argument is matched first, or do not agree on how many there are. (What the compiler of matches finds; the matches specification, 18.3.)
/// "clause 2 has", "clauses 1, 3 have".
/// "clause 2", "clauses 1, 3".
/// How many explicit patterns a clause writes.
/// What is found.
fn clauses_have(to: &mut Wording, clauses: &[Clause]) {
fn these_clauses(to: &mut Wording, clauses: &[Clause]) {
impl Finding {
impl Worded for Finding {
pub enum Finding in NotExactSplit {
pub struct Writes {
shaped! {
shaped! {
use super::matches::{self, Clause, Of, PatPlace};
use super::{Worded, Wording, matches_words};
}
}
}
}
}
}
}
}
