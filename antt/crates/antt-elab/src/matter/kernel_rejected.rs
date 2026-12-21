// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `KernelRejected`: what the ELABORATOR refuses ahead of the kernel, under the kernel's own kinds, so that the refusal stands at the text that is at fault and not at the whole term; and because
//! the elaborator may evaluate a term before the kernel has checked it. The kernel's own refusals are here too, under whichever kind each has (`of ItsOwn`):
//! their sentences are still words.

use super::at_a_limit::WhereATaskStopped;
use super::clauses::OnlyLines;
use super::reason::Reason;
use super::{NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
use crate::elab::error::{Limit, LimitMet};

shaped! {
/// What is found.
pub enum Finding in KernelRejected {
    /// A limit was met while a record's projection functions were built. The record and its fields are admitted, and no projection function is. The error's place is the record's name.
    BuildingProjectionFunctionsMetALimit = "building-projection-functions-met-a-limit" of ResourceLimit {
        met: LimitMet,
    },
    /// A face of an extension type, over its own dimensions alone, can never hold. The error's place is the face's formula.
    DeadFaceOfAnExtensionType = "dead-face-of-an-extension-type" of ExtBoundaryScope { face: ShownTerm },
    /// The kernel refuses a definition that antt derives for a `data` declaration, because it stands at too large a universe level: the derived definitions stand a level above the type. The type
    /// and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    DerivedDefinitionAtTooLargeALevel = "derived-definition-at-too-large-a-level" of LevelTooLarge {
        definition: Box<NamedItem>,
        /// what the kernel said
        sentence: Box<NotYet>,
    },
    /// A definition that antt derives for a `data` declaration met a limit, as it was built or as the kernel checked it. The type and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    DerivedDefinitionMetALimit = "derived-definition-met-a-limit" of ResourceLimit {
        definition: Box<NamedItem>,
        /// which limit, if the refusal named it
        limit: Option<Limit>,
        /// what was said of it: by the kernel, where it stood and the limit's own sentence; by the code that builds the definition, which counts the nodes that it makes against the step limit; or, of
        /// the arena or the stack while the term is built, the limit's own sentence and nothing before it
        sentence: Box<NotYet>,
    },
    /// The kernel refuses a term or a declaration, or meets a limit while it checks one. The error's place is the part that the kernel names, if it names one that stands in the text.
    RefusedByTheKernel = "refused-by-the-kernel" of ItsOwn {
        refused: Box<Refused>,
        /// whose the open levels are that the sentence shows, and the variables that the text at the place cannot write, and which definitions among its terms have holes
        whose: Reason,
    },
    /// A limit was met while a declaration was elaborated. antt could not tell whether the text is right. The error's place is the declaration's name, or the value of an `open` line.
    /// If `stopped` has fewer steps than `met`, the kernel's check met the step limit first, and `stopped` tells of a second elaboration, which was cut short.
    ElaborationMetALimit = "elaboration-met-a-limit" of ResourceLimit {
        met: LimitMet,
        stopped: Box<WhereATaskStopped>,
    },
    /// The empty system stands at a partial type `[ψ] → A` whose ψ does not hold already.
    EmptySystemAtAPartialType = "empty-system-at-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
    },
    /// The empty system stands at a partial type `[ψ] → A` whose ψ holds already.
    EmptySystemWhereOneMustBeDefined = "empty-system-where-one-must-be-defined" of CofibrationNotEntailed {
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        needed: Option<ShownTerm>,
    },
    /// A face of an extension type mentions a cofibration variable. The error's place is the face's formula.
    FaceMentionsACofibrationVariable = "face-mentions-a-cofibration-variable" of ExtBoundaryScope {
        written: Box<FaceOfAnExtensionType>,
    },
    /// A face of an extension type mentions a dimension that is bound outside the type. The error's place is the face's formula.
    FaceMentionsAnOuterDimension = "face-mentions-an-outer-dimension" of ExtBoundaryScope {
        /// the dimension; none: antt finds no name for it, and calls it `k`
        outer: Option<NamedItem>,
        /// the formula has a `∀`, and mentions the dimension once that is eliminated
        after_a_forall: bool,
        written: Box<FaceOfAnExtensionType>,
    },
    /// The faces of a system at a partial type `[ψ] → A` do not cover ψ, which has one branch.
    FacesDoNotCoverAPartialType = "faces-do-not-cover-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
    },
    /// The faces of a system at a partial type `[ψ] → A` do not cover some of the several branches of ψ.
    FacesDoNotCoverBranchesOfAPartialType = "faces-do-not-cover-branches-of-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
        /// the branches on all of which no face holds
        bare: Vec<ShownTerm>,
    },
    /// The faces of a system that stands as a term or as a type do not cover the context.
    FacesDoNotCoverTheContext = "faces-do-not-cover-the-context" of CofibrationNotEntailed {
        /// the faces' disjunction
        together: ShownTerm,
    },
    /// The faces of a system at a partial type `[ψ] → A` whose ψ holds already do not cover the context.
    FacesDoNotCoverWhereOneMustBeDefined = "faces-do-not-cover-where-one-must-be-defined" of CofibrationNotEntailed {
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        needed: Option<ShownTerm>,
    },
    /// An `hcom` is checked against a pretype.
    HcomInAPretype = "hcom-in-a-pretype" of NotKan {
        expected: ShownTerm,
        only_lines: Option<OnlyLines>,
    },
    /// A limit was met while a `data` declaration was read for the definitions that antt derives from it, before any of them was built. The type and its constructors are admitted, and nothing is
    /// derived. The error's place is the type's name.
    PreparingTheDerivedDefinitionsMetALimit = "preparing-the-derived-definitions-met-a-limit" of ResourceLimit {
        /// the declaration's sorts: several, of a `mutual` block
        sorts: Vec<NamedItem>,
        /// which limit, if the refusal named it
        limit: Option<Limit>,
        /// the limit's own sentence, and after it which comparison was under way
        sentence: Box<NotYet>,
    },
    /// A `vin` is written at another dimension than the V type that it is checked against has. The error's place is the dimension.
    VinAtAnotherDimension = "vin-at-another-dimension" of ExpectedVType {
        written: ShownTerm,
        of_the_type: ShownTerm,
    },
    /// A `vproj` is written at another dimension than the V type of what it projects from has. The error's place is the dimension.
    VprojAtAnotherDimension = "vproj-at-another-dimension" of TypeMismatch {
        written: ShownTerm,
        of_the_type: ShownTerm,
    },
}
}

shaped! {
/// A face `φ ↦ u` of an extension type `(ī : 𝕀) → A [ … ]`, with what the sentence needs to propose other spellings.
pub struct FaceOfAnExtensionType {
    /// φ
    pub face: ShownTerm,
    /// ī
    pub dimensions: Vec<NamedItem>,
    /// A
    pub family: Family,
    /// u, as its author wrote it. (Where another front end built the tree, the sentence leaves it as `…`: see [`Family::AsPrinted`].)
    pub body: Quoted,
}
}

shaped! {
/// The family of an extension type, as a sentence sets it into a spelling that it proposes.
pub enum Family {
    /// the author's own text
    AsWritten { text: Quoted },
    /// antt's print of it, where another front end built the tree: that front end's words set into antt's spelling would be neither language
    AsPrinted { term: ShownTerm },
}
}

impl Worded for Family {
    /// In brackets unless it is one word, so that the proposed spellings are read as they are written.
    fn word(&self, to: &mut Wording) {
        let one_word = match self {
            Family::AsWritten { text } => !text.text().is_some_and(|text| text.contains(' ')),
            Family::AsPrinted { term } => !term.part().print().contains(' '),
        };
        if !one_word {
            to.words("(");
        }
        match self {
            Family::AsWritten { text } => to.quoted(text),
            Family::AsPrinted { term } => to.print_of(term),
        };
        if !one_word {
            to.words(")");
        }
    }
}

impl FaceOfAnExtensionType {
    /// "i j"
    fn telescope(&self, to: &mut Wording) {
        to.list(&self.dimensions, " ", |to, d| {
            to.name(d);
        });
    }

    /// u, or `…` where the family is antt's print: the proposed spellings hold none of another front end's words.
    fn body(&self, to: &mut Wording) {
        match self.family {
            Family::AsWritten { .. } => to.quoted(&self.body),
            Family::AsPrinted { .. } => to.words("…"),
        };
    }

    /// "the face `φ` mentions "
    fn mentions(&self, to: &mut Wording) {
        to.words("the face `").term(&self.face).words("` mentions ");
    }

    /// What an extension type's faces may mention, after what this one does.
    fn may_mention_only(&self, to: &mut Wording) {
        to.words("; an extension type's faces may mention only its own bound dimension(s) ")
            .list(&self.dimensions, ", ", |to, d| {
                to.words("`").name(d).words("`");
            })
            .words(
                " and `0`, `1` (otherwise the type is not Kan, so it is not an extension type): ",
            );
    }

    /// "(i j : 𝕀) → (A [ φ ↦ u ])", without the mark that opens it.
    fn the_subtype_under_the_binder(&self, to: &mut Wording) {
        to.words("(");
        self.telescope(to);
        to.words(" : 𝕀) → (")
            .clause(&self.family)
            .words(" [ ")
            .term(&self.face)
            .words(" ↦ ");
        self.body(to);
        to.words(" ])");
    }
}

/// "the expected type `[ψ] → …` needs this system defined"
fn needs(to: &mut Wording, needed: &ShownTerm) {
    to.words("the expected type `[")
        .term(needed)
        .words("] → …` needs this system defined");
}

/// That ψ holds already, and what follows of it.
fn holds_already(to: &mut Wording, needed: &Option<ShownTerm>) {
    match needed {
        None => {
            to.words("the cofibration of the expected partial type already holds, so this system must be defined everywhere here");
        }
        Some(needed) => {
            to.words("`").term(needed).words("` already holds and ");
            needs(to, needed);
        }
    }
}

/// "the definition `N.NoConfusion` generated from this declaration was refused"
fn the_definition_was_refused(to: &mut Wording, definition: &NamedItem) {
    to.words("the definition `")
        .name(definition)
        .words("` generated from this declaration was refused");
}

