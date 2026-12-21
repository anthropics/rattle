// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `OverlappingClauses`: an earlier clause takes all that a later one matches, as found by the compiler of matches (the matches specification, 18.3).

use super::matches::{Clause, Form, Of};
use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in OverlappingClauses {
    /// A clause takes all that later clauses match (the matches specification, 4.4).
    MatchOverlap = "match-overlap" {
        of: Box<Of>,
        /// the clause that takes the case, and those later ones
        clauses: Vec<Clause>,
        /// a name in the first of them that may have been meant for a constructor
        meant: Option<Box<Meant>>,
    },
}
}

shaped! {
/// A pattern's variable that is spelled like a constructor of its type, or nearly.
pub struct Meant {
    /// the variable
    pub variable: NamedItem,
    /// the constructor, as the file can write it
    pub constructor: NamedItem,
}
}

impl Worded for Finding {
