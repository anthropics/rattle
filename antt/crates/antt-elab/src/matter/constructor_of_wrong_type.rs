









                                    .list(several, ", ", |to, c| ticked(to, c))
                                    .words(", which this pattern's name may stand for, is a constructor of `");
                                ticked(to, only);
                                to.words(", and none of them is a constructor of `");
                                to.words("none of ")
                                to.words("this pattern's name may stand for several constructors ");
                            ", ",
                            &all[..all.len().min(TOLD)],
                            .clause(of)
                            .collect();
                            .filter(|(k, c)| many[..*k].iter().all(|d| d.spelled() != c.spelled()))
                            .map(|(_, c)| c)
                            .name(constructor)
                            .name(data)
                            .name_in_a_list(constructor)
                            .words(", a DIFFERENT data type of the same spelling; bring the intended type's constructors into scope (`from M use …, ")
                            .words("` in scope at this point is the constructor of ")
                            .words("`) or qualify them");
                            .words("`, the data type that the expected type `");
                            [only] => {
                            several => {
                            ticked,
                            to.advice().words(THE_REFL_OF_PATHS);
                            to.words(", …");
                            to.words(": it is a constructor of ").clause(of);
                            }
                            }
                        );
                        ..
                        // (each spelling once: two constructors of one spelling are told apart by the types to which they belong, below)
                        1 => ": it belongs to ",
                        _ => ": they belong to ",
                        data_type: None, ..
                        data_type: Some(data),
                        false => "`, which is not a data type",
                        if !of.0.is_empty() {
                        if all.len() > TOLD {
                        if ends_in.as_ref().is_some_and(|e| e.refl_at_a_path) {
                        let spellings: Vec<&NamedItem> = (many.iter().enumerate())
                        match &spellings[..] {
                        reason.word_on(to);
                        ticked(to, only);
                        to.clause(reason);
                        to.words(" is no constructor of `");
                        to.words(" — the `")
                        to.words("), a variable or `_`");
                        to.words("`")
                        to.words("`");
                        to.words("the data type that the expected type `");
                        to.words("this pattern's constructor ");
                        to.words("this pattern's name stands for no constructor that is admitted, and so for none of `");
                        to.words("write a variable or `_`: the type has no constructor");
                        to.words("write one of its constructors (").list(
                        true => "`, which does not end in a data type",
                        }
                        }
                        }
                        }
                    .clause(reason);
                    .list(belong_to, " / ", ticked);
                    .name(constructor)
                    .term(expected)
                    .words("` is not a constructor of ");
                    .words("`, the type that is matched on here");
                    .words(match beneath_binders {
                    // (the name belongs to a data type that was not admitted, and to nothing else)
                    // (this clause names the owner, and stands where the reason's first clause would)
                    [] => {
                    [] => {
                    [only] => {
                    all => {
                    belong_to,
                    false => {
                    many => {
                    matched_at,
                    None => "`",
                    None => {
                    quoted,
                    reason,
                    Some(_) => "` ends in",
                    Some(EndsIn {
                    Some(EndsIn {
                    spelled_alike,
                    to.advice().words(THE_REFL_OF_PATHS);
                    to.words(" (`").term(matched_at).words("`)");
                    to.words(" of ").clause(of);
                    to.words(", a DIFFERENT data type that is spelled alike (the prelude's, or another module's): the constructor that is in scope under this name is that one's");
                    to.words("`").name(c).words("`");
                    to.words(match candidates.len() {
                    true => {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    })
                    }) => {
                    }) => {
                ..
                // (a long declaration's constructors are not all told: the first few show what is meant)
                // (or the sentence reads "no constructor of `Dec` …: it belongs to `Dec`")
                beneath_binders,
                candidates,
                const TOLD: usize = 8;
                constructor,
                constructor,
                constructors,
                data_type,
                ends_in,
                expected,
                expected,
                if !belong_to.is_empty() {
                if !of.0.is_empty() {
                if *quoted {
                if *refl_at_a_path {
                if *spelled_alike {
                let TheTwoTypes {
                let ticked = |to: &mut Wording, c: &NamedItem| {
                match &candidates[..] {
                match &constructors[..] {
                match ends_in.as_deref() {
                match of_the_same_spelling {
                of,
                of,
                of_the_same_spelling,
                reason,
                reason,
                refl_at_a_path,
                to.clause(reason).advice();
                to.name(data_type)
                to.name(owner);
                to.term(expected).words(match ends_in {
                to.words(", is checked against `")
                to.words("`")
                to.words("`").name(constructor).words("`, a constructor");
                types,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } = &**types;
                });
                };
            .list(&self.0, "` / `", |to, owner| {
            .words("`");
            _ => None,
            Finding::AtNoDataType {
            Finding::MatchWrongConstructor {
            Finding::MatchWrongConstructor { of, .. } => Some(of),
            Finding::OfAnotherDataType {
            }
            }
            }
            } => {
            } => {
            } => {
            })
        /// binders of the expected type were peeled for the constructor's missing fields: it is what the type ends in that is no data type
        /// one of those data types is spelled like the expected one, and is another
        /// the constructors that the type has, in the declaration's order
        /// the data type that is matched on
        /// the expected type is a path's, and the constructor is `Prim.refl`
        /// the type that is matched on, and those to which the candidates belong (boxed: a finding has a largest size)
        /// the whole type, as it stood before its binders were peeled
        /// the whole type, as it stood before its binders were peeled
        /// what scope checking found for the pattern's name: none is the type's
        beneath_binders: bool,
        candidates: Vec<NamedItem>,
        constructor: Box<NamedItem>,
        constructor: Box<NamedItem>,
        constructors: Vec<NamedItem>,
        data_type: Box<NamedItem>,
        ends_in: Option<Box<EndsIn>>,
        expected: ShownTerm,
        expected: ShownTerm,
        match self {
        match self {
        of: Box<Of>,
        of: Owners,
        of: Owners,
        of_the_same_spelling: bool,
        reason: Reason,
        reason: Reason,
        refl_at_a_path: bool,
        to.words("`")
        types: Box<TheTwoTypes>,
        }
        }
    /// "`X` / `Y`"
    /// A constructor is checked against a data type that does not declare it.
    /// A constructor is checked against something that is no data type.
    /// A pattern's constructor is none of the constructors of the data type that is matched on (the matches specification, 4.6, 18.7).
    /// it is written otherwise than by the data type's bare name: so the sentence quotes it
    /// one of those is another data type that is spelled as the one that is matched on
    /// the data type that the expected type ends in, where its declaration can be read
    /// the data types to which the candidates belong, by their names, each once; none where none was admitted
    /// the expected type is a path's, and the constructor is `Prim.refl`
    /// The match that this finding refuses, if the compiler of matches made it ([`super::Matter::of_a_match`]).
    /// the type that is matched on, as the text has it
    /// what of the quoted type's names the text cannot write
    AtNoDataType = "constructor-at-no-data-type" {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    MatchWrongConstructor = "match-wrong-constructor" {
    OfAnotherDataType = "constructor-of-another-data-type" {
    pub belong_to: Vec<NamedItem>,
    pub data_type: Option<NamedItem>,
    pub matched_at: ShownTerm,
    pub quoted: bool,
    pub reason: Reason,
    pub refl_at_a_path: bool,
    pub spelled_alike: bool,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    }
    }
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ConstructorOfWrongType`: a constructor is checked against a type that it does not build.
/// Binders of the expected type were peeled for the constructor's missing fields.
/// Of a pattern's constructor that is none of the type's: the type that is matched on, and the data types to which the candidates do belong.
/// The data types that declare the candidates of a constructor's name, in the order of their whole names; none, if none of them is admitted.
/// What is found.
const THE_REFL_OF_PATHS: &str = "bring in the `refl` of paths with a `use` line, from the module that has `◌≡◌`, or write the path from `a` to `a` as `λ i. a`";
impl Finding {
impl Worded for Finding {
impl Worded for Owners {
pub enum Finding in ConstructorOfWrongType {
pub struct EndsIn {
pub struct Owners(pub Vec<NamedItem>);
pub struct TheTwoTypes {
shaped! {
shaped! {
shaped! {
shaped! {
use super::matches::Of;
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};
}
}
}
}
}
}
}
}
}
}
