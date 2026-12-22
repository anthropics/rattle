




                        .name(data_type)
                        .words("`")
                        .words("`, one of the data types"),
                    "this match needs a definition that antt derives from the declaration of `",
                    .name(constructor)
                    .name(function)
                    .name(item)
                    .name(item)
                    .name(item)
                    .name(item)
                    .name(record)
                    .name(sort)
                    .words("` cannot be unfolded because it was not admitted: it has an error, a hole, or an implicit argument that could not be determined. Mend `")
                    .words("` first");
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked");
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked");
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this constructor's type cannot be read");
                    .words("` was not admitted (it has holes or was rejected), so its derived definitions cannot be used");
                    .words("` was not admitted, so what opens one of its values cannot be checked");
                    .words("` was not elaborated (an earlier error in its block), so this cannot be checked");
                    false => to.words("the data type"),
                    true => to
                )
                .advice()
                .name(data_type)
                .name(data_type)
                .words("`");
                .words("`, and those were not admitted, so this cannot be checked")
                .words("mend first what is told at the declaration of `")
                constructor,
                data_type,
                match one_of_several {
                one_of_several,
                to.words(
                to.words(" of constructor `")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`").name(sort).words("` ").not_yet(why);
                to.words("record `")
                to.words("the `where`-bound function `")
                };
            _ => None,
            Finding::DataTypeOfAConstructorNotAdmitted {
            Finding::DerivedDefinitionsOfWhatWasNotAdmitted { sort } => {
            Finding::DerivedDefinitionsWereRefused { sort, why } => {
            Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted { data_type, .. } => {
            Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted { of, .. } => Some(of),
            Finding::NotAdmitted { item } => {
            Finding::OpenedRecordNotAdmitted { record } => {
            Finding::TypeOfAConstructorEndsInIt { item } => {
            Finding::UnfoldingOfIt { item } => {
            Finding::WhereFunctionWasNotElaborated { function } => {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => {
        /// (It stands for nothing in the kernel: `whole()` is `None`.)
        /// (It stands for nothing in the kernel: `whole()` is `None`.)
        /// several data types declare a constructor of this name, and this one was not admitted
        /// the data type
        /// which derived definition the match needs
        /// which rule of the matches specification was asking, and which of its premises
        asked: Box<Asked>,
        constructor: NamedItem,
        data_type: Box<NamedItem>,
        data_type: NamedItem,
        item: NamedItem,
        item: NamedItem,
        match self {
        match self {
        of: Box<Of>,
        one_of_several: bool,
        wanted: Derived,
        }
        }
    /// A constructor is used whose data type was not admitted.
    /// A constructor's type ends in an application of a name that was not admitted, so that antt cannot tell whether it spells a path type.
    /// A derived definition of a data type is named, and the type's derived definitions were refused when it was declared.
    /// A derived definition of a data type that was not admitted is named.
    /// A front end's `open` names a record that was not admitted.
    /// A name is used that was not admitted; or, of a section of a constructor, its data type was not. (As in all findings of this kind, the name is bare, with no whole name: it stands for
    /// A term names a `where`-bound function that was not elaborated, for an earlier error in its block. (No text is known to reach it: a block is read no further than its first error.)
    /// An `unfolding` line, or an `unfold … in`, names a definition that was not admitted.
    /// nothing in the kernel.)
    /// specification, 18.6).
    /// The match needs a definition that antt derives from a data type's declaration (`no_confusion`, `Below` and their like), and those of that type were refused when it was declared (the matches
    /// The match that this finding refuses, if it is a refusal from the compiler of matches ([`super::Matter::of_a_match`]).
    DataTypeOfAConstructorNotAdmitted = "data-type-of-a-constructor-not-admitted" {
    DerivedDefinitionsOfWhatWasNotAdmitted = "derived-definitions-of-what-was-not-admitted" { sort: NamedItem },
    DerivedDefinitionsWereRefused = "derived-definitions-were-refused" { sort: NamedItem, why: NotYet },
    fn word(&self, to: &mut Wording) {
    MatchNeedsDerivedDefinitionsThatWereNotAdmitted = "match-needs-derived-definitions-that-were-not-admitted" {
    NotAdmitted = "not-admitted" { item: NamedItem },
    OpenedRecordNotAdmitted = "opened-record-not-admitted" { record: NamedItem },
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    TypeOfAConstructorEndsInIt = "type-of-a-constructor-ends-in-what-was-not-admitted" {
    UnfoldingOfIt = "unfolding-of-what-was-not-admitted" {
    WhereFunctionWasNotElaborated = "where-function-was-not-elaborated" { function: NamedItem },
    }
    }
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `DependsOnUnadmitted`: a declaration mentions one that was not admitted, or needs what is derived from one.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in DependsOnUnadmitted {
shaped! {
use super::matches::{Asked, Derived, Of};
use super::{NamedItem, NotYet, Worded, Wording};
}
}
}
}
