// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `reify` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// Why `reify` does not take a goal.
pub enum Outside {
    /// A path's right end, or the type of a field, names another field.
    NamesAField,
    /// A path's left end names the expression on which it is stuck in another place too.
    NamesItsExpressionAgain,
    /// A record type of the goal has a field that is private to another module.
    HasAPrivateField,
    /// A path lies over a line of types that varies.
    LineVaries,
    /// No path is stuck on the field, and its type is no type of lists.
    NothingTells { of_type: ShownTerm },
    /// Two paths are stuck on one field.
    TwoPathsTell { of_type: ShownTerm },
    /// The type of an expression is no data type, or has an index or a path constructor.
    NoPlainData { of_type: ShownTerm },
    /// The type of the field in which atoms are looked up is no type of lists, or its elements are not of the type of the evaluator's values.
    NoList { of_type: ShownTerm },
    /// Atoms 0 and 1 are not looked up as the outermost element of that field and the next.
    CountsOtherwise { of_type: ShownTerm },
    /// The goal has more fields than `reify` reads, those of the records in it counted.
    TooManyFields { most: u64 },
}
}

impl Worded for Outside {
    fn word(&self, to: &mut Wording) {
        let (before, term, after) = match self {
            Outside::NamesAField => {
                to.words("the right end of a path, or the type of a field, names another field");
                return;
            }
            Outside::NamesItsExpressionAgain => {
                to.words("the left end of a path, as it computes, names its expression more than once. This happens if the evaluator has nested patterns, a record pattern before the expression, or a catch-all clause in a `mutual` block, or if the type of an argument names the expression");
                return;
            }
            Outside::LineVaries => {
