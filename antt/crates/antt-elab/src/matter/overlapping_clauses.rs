





                        .name(&meant.constructor)
                        .words("` names no constructor here, so it is a variable and matches every value; for the constructor write `")
                        .words("`"),
                        to.number(u64::from(c.number));
                    .advice();
                    .clause(&of.label)
                    .list(clauses, ", ", |to, c| {
                    .words(" all match `")
                    .words("`: the first takes it, so the others can never apply")
                    None => to.words("take out all but one, or put the narrower patterns first"),
                    Some(meant) => (to.words("`").name(&meant.variable))
                    })
                let an_elim = matches!(of.written_as, Form::LocalElim);
                match meant {
                to.words(if an_elim { "cases " } else { "clauses " })
                };
            Finding::MatchOverlap { of, .. } => Some(of),
            Finding::MatchOverlap { of, clauses, meant } => {
            }
        /// a name in the first of them that may have been meant for a constructor
        /// the clause that takes the case, and those later ones
        clauses: Vec<Clause>,
        match self {
        match self {
        meant: Option<Box<Meant>>,
        of: Box<Of>,
        }
        }
    /// A clause takes all that later clauses match (the matches specification, 4.4).
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    /// the constructor, as the file can write it
    /// the variable
    fn word(&self, to: &mut Wording) {
    MatchOverlap = "match-overlap" {
    pub constructor: NamedItem,
    pub variable: NamedItem,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    }
    }
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `OverlappingClauses`: an earlier clause takes all that a later one matches, as found by the compiler of matches (the matches specification, 18.3).
/// A pattern's variable that is spelled like a constructor of its type, or nearly.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in OverlappingClauses {
pub struct Meant {
shaped! {
shaped! {
use super::matches::{Clause, Form, Of};
use super::{NamedItem, Worded, Wording};
}
}
}
}
}
}
