// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ConstructorOfWrongType`: a constructor is checked against a type that it does not build.

use super::matches::Of;
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ConstructorOfWrongType {
    /// A constructor is checked against something that is no data type.
    AtNoDataType = "constructor-at-no-data-type" {
        constructor: Box<NamedItem>,
        of: Owners,
        /// the whole type, as it stood before its binders were peeled
        expected: ShownTerm,
        /// binders of the expected type were peeled for the constructor's missing fields: it is what the type ends in that is no data type
        beneath_binders: bool,
        /// the expected type is a path's, and the constructor is `Prim.refl`
        refl_at_a_path: bool,
        reason: Reason,
    },
    /// A constructor is checked against a data type that does not declare it.
    OfAnotherDataType = "constructor-of-another-data-type" {
        constructor: Box<NamedItem>,
        of: Owners,
        /// one of those data types is spelled like the expected one, and is another
        of_the_same_spelling: bool,
        /// the whole type, as it stood before its binders were peeled
        expected: ShownTerm,
        ends_in: Option<Box<EndsIn>>,
        reason: Reason,
    },
    /// A pattern's constructor is none of the constructors of the data type that is matched on (the matches specification, 4.6, 18.7).
    MatchWrongConstructor = "match-wrong-constructor" {
        of: Box<Of>,
        /// what scope checking found for the pattern's name: none is the type's
        candidates: Vec<NamedItem>,
        /// the data type that is matched on
        data_type: Box<NamedItem>,
        /// the constructors that the type has, in the declaration's order
        constructors: Vec<NamedItem>,
        /// the type that is matched on, and those to which the candidates belong (boxed: a finding has a largest size)
        types: Box<TheTwoTypes>,
    },
}
}

shaped! {
/// Of a pattern's constructor that is none of the type's: the type that is matched on, and the data types to which the candidates do belong.
pub struct TheTwoTypes {
    /// the type that is matched on, as the text has it
    pub matched_at: ShownTerm,
    /// it is written otherwise than by the data type's bare name: so the sentence quotes it
    pub quoted: bool,
    /// the data types to which the candidates belong, by their names, each once; none where none was admitted
    pub belong_to: Vec<NamedItem>,
    /// one of those is another data type that is spelled as the one that is matched on
    pub spelled_alike: bool,
    /// what of the quoted type's names the text cannot write
    pub reason: Reason,
}
}

shaped! {
/// The data types that declare the candidates of a constructor's name, in the order of their whole names; none, if none of them is admitted.
pub struct Owners(pub Vec<NamedItem>);
}

shaped! {
/// Binders of the expected type were peeled for the constructor's missing fields.
pub struct EndsIn {
    /// the data type that the expected type ends in, where its declaration can be read
    pub data_type: Option<NamedItem>,
    /// the expected type is a path's, and the constructor is `Prim.refl`
    pub refl_at_a_path: bool,
}
}

const THE_REFL_OF_PATHS: &str = "bring in the `refl` of paths with a `use` line, from the module that has `◌≡◌`, or write the path from `a` to `a` as `λ i. a`";

impl Worded for Owners {
    /// "`X` / `Y`"
    fn word(&self, to: &mut Wording) {
        to.words("`")
            .list(&self.0, "` / `", |to, owner| {
                to.name(owner);
            })
            .words("`");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AtNoDataType {
                constructor,
                of,
                expected,
                beneath_binders,
                refl_at_a_path,
                reason,
            } => {
                to.words("`").name(constructor).words("`, a constructor");
                if !of.0.is_empty() {
                    to.words(" of ").clause(of);
                }
                to.words(", is checked against `")
                    .term(expected)
                    .words(match beneath_binders {
                        true => "`, which does not end in a data type",
                        false => "`, which is not a data type",
                    })
                    .clause(reason);
                if *refl_at_a_path {
                    to.advice().words(THE_REFL_OF_PATHS);
                }
            }
            Finding::OfAnotherDataType {
                constructor,
                of,
                of_the_same_spelling,
                expected,
                ends_in,
                reason,
            } => {
                to.words("`")
                    .name(constructor)
                    .words("` is not a constructor of ");
                match ends_in.as_deref() {
                    Some(EndsIn {
                        data_type: Some(data),
                        ..
                    }) => {
