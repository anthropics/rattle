




                "` is no data type without indices and path constructors",
                "`",
                "`, and the look-up does not give atom 0 the outermost element and atom 1 the next",
                "`, which is no type of lists of the evaluator's values: one constructor with no field, and one with a value and the rest",
                "`. The goal's type and the evaluator have to unfold here, and the call has to be the whole left end, under no binder: bind the goal's arguments first",
                "no path `run … e ≡ t` is stuck on the field of type `",
                "the atoms are to be put into `",
                "the atoms are to be put into `",
                ("two paths are stuck on one field of type `", of_type, "`")
                of_type,
                of_type,
                of_type,
                of_type,
                return;
                return;
                return;
                return;
                return;
                to.words(" fields, counting those of the records in it");
                to.words("a path lies over a line of types that varies");
                to.words("a record has a field that is private to another module");
                to.words("the goal has more than ").number(*most);
                to.words("the left end of a path, as it computes, names its expression more than once. This happens if the evaluator has nested patterns, a record pattern before the expression, or a catch-all clause in a `mutual` block, or if the type of an argument names the expression");
                to.words("the right end of a path, or the type of a field, names another field");
            ),
            ),
            ),
            ),
            Outside::CountsOtherwise { of_type } => (
            Outside::HasAPrivateField => {
            Outside::LineVaries => {
            Outside::NamesAField => {
            Outside::NamesItsExpressionAgain => {
            Outside::NoList { of_type } => (
            Outside::NoPlainData { of_type } => (
            Outside::NothingTells { of_type } => (
            Outside::TooManyFields { most } => {
            Outside::TwoPathsTell { of_type } => {
            }
            }
            }
            }
            }
            }
        let (before, term, after) = match self {
        to.words(before).term(term).words(after);
        };
    ". A clause is used if its head is an operation that does not compute (an `abbrev` such as `&&` does: use a shut copy) and it shows each field in one way: as it is, or in one call that names nothing else of the clause. No field is seen under `coe`, `hcom`, a path constructor, a face, or a type of lines other than a path in one type",
    ". Clauses not used: `",
    /// A path lies over a line of types that varies.
    /// A path's left end names the expression on which it is stuck in another place too.
    /// A path's right end, or the type of a field, names another field.
    /// A record type of the goal has a field that is private to another module.
    /// Atoms 0 and 1 are not looked up as the outermost element of that field and the next.
    /// No path is stuck on the field, and its type is no type of lists.
    /// The goal has more fields than `reify` reads, those of the records in it counted.
    /// The type of an expression is no data type, or has an index or a path constructor.
    /// The type of the field in which atoms are looked up is no type of lists, or its elements are not of the type of the evaluator's values.
    /// Two paths are stuck on one field.
    CountsOtherwise { of_type: ShownTerm },
    fn word(&self, to: &mut Wording) {
    HasAPrivateField,
    LineVaries,
    NamesAField,
    NamesItsExpressionAgain,
    NoList { of_type: ShownTerm },
    NoPlainData { of_type: ShownTerm },
    NothingTells { of_type: ShownTerm },
    TooManyFields { most: u64 },
    TwoPathsTell { of_type: ShownTerm },
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `reify` finds, as data and in words.
/// What comes before the names of the constructors whose clauses are not used, each with its closing backtick, and what after.
/// Why `reify` does not take a goal.
];
antt_elab::shaped! {
impl Worded for Outside {
pub enum Outside {
pub(crate) const NOT_USED: [&str; 2] = [
use super::*;
}
}
}
