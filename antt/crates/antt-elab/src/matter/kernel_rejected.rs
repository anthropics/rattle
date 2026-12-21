


















                        None => to.words("k"),
                        Some(outer) => to.name(outer),
                        to.words("each");
                    "` is meant, that is the cubical subtype under the binder, parenthesized — `",
                    "` should be one of this cube's dimensions, bind it in the same telescope — `(",
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .clause(&written.family)
                    .clause(&written.family)
                    .clause(&written.family)
                    .limit_met(*met);
                    .list(bare, ", nor on all of ", ticked)
                    .term(&written.face)
                    .term(&written.face)
                    .term(expected)
                    .term(face)
                    .term(needed)
                    .term(needed)
                    .term(needed)
                    .term(needed)
                    .term(of_the_type)
                    .term(of_the_type)
                    .term(of_the_type)
                    .term(of_the_type)
                    .term(together)
                    .term(written)
                    .term(written)
                    .words(" [ ")
                    .words(" [ … ]`; if the family restricted on a face of the OUTER `");
                    .words(" ] → ")
                    .words(" …`: a `vin` takes the same dimension as its type")
                    .words(" …`: a `vproj` takes the same dimension as that type")
                    .words(" ↦ ");
                    .words("` can never hold, so its body would never be checked or used: an extension type refuses a dead face")
                    .words("` here");
                    .words("` here");
                    .words("` holds")
                    .words("` is not entailed (a system must be total where it stands; under a face or a partial type it may be partial)");
                    .words("` or the cubical subtype `")
                    .words("`");
                    .words("`, but the element it projects from has type `V ")
                    .words("`, but the type expected here is `V ")
                    .words("`, is a pretype: it is, or has inside it, a cubical subtype, a partial type, a function from `𝕀`, `𝔽` or a proof type");
                    .words("`, where ");
                    .words("`, where ");
                    .words("add a face for ");
                    .words("add a face for the rest of it");
                    .words("add a face for the rest of it");
                    .words("drop it (a cube with NO faces is written with the empty system `[ ]`)");
                    .words("give it faces that cover `")
                    .words("write `")
                    .words("write `")
                    [only] => ticked(to, only),
                    _ => {
                    match outer {
                    to.clause(only);
                    to.words(" (after eliminating its `∀`)");
                    to.words("`").term(branch).words("`");
                    to.words("if the type of lines is meant, write `(i : 𝕀) → A [ ]`; otherwise ");
                    }
                    };
                " and `0`, `1` (otherwise the type is not Kan, so it is not an extension type): ",
                );
                );
                after_a_forall,
                definition,
                definition,
                expected,
                holds_already(to, needed);
                holds_already(to, needed);
                if *after_a_forall {
                if let Some(only) = only_lines {
                if only_lines.is_some() {
                let outer = |to: &mut Wording| {
                let ticked = |to: &mut Wording, branch: &ShownTerm| {
                limit,
                limit,
                match &bare[..] {
                needs(to, needed);
                needs(to, needed);
                needs(to, needed);
                nothing_is_derived(to, sentence);
                nothing_is_derived(to, sentence);
                nothing_is_derived(to, sentence);
                of_the_type,
                of_the_type,
                only_lines,
                outer(to);
                outer(to);
                outer(to);
                outer(to);
                outer,
                sentence,
                sentence,
                sentence,
                sorts: _,
                super::resource_limit::quotes_the_sentence_of(to, *limit);
                super::resource_limit::quotes_the_sentence_of(to, *limit);
                the_definition_was_refused(to, definition);
                the_definition_was_refused(to, definition);
                to.advice().words("give it a face that holds here");
                to.advice();
                to.clause(&**refused).clause(whose);
                to.words(
                to.words(
                to.words(" ");
                to.words(" : 𝕀) → ")
                to.words(" ]` — under the binder if a line of them is meant: `");
                to.words(" wherever `")
                to.words(": none of them holds on all of ")
                to.words(": none of them holds on all of it")
                to.words(": none of them holds on all of it")
                to.words("` — a pretype, written explicitly");
                to.words("` — pretypes, written as such");
                to.words("`").name(d).words("`");
                to.words("`");
                to.words("`, a dimension bound outside this type");
                to.words("`hcom` composes in a Kan type (one in some `Type ℓ`), but the type expected here, `")
                to.words("a cofibration variable");
                to.words("a type that depends on an arbitrary cofibration is the partial type `[ ")
                to.words("building this record's projection functions was refused — the record and its fields are admitted, but no `R.f` is: ")
                to.words("if `");
                to.words("put the `hcom` where the goal is the Kan type itself — for a function into a subtype write `λ x. hcom …`, which composes at the subtype's base and checks its faces");
                to.words("the definitions that are generated from this declaration were refused before any was built");
                to.words("the empty system `[ ]` is defined nowhere, but ");
                to.words("the empty system `[ ]` is defined nowhere, but here ");
                to.words("the face `")
                to.words("these faces do not cover `")
                to.words("these faces do not cover `")
                to.words("these faces do not cover the context here, where ");
                to.words("these faces do not cover the context here: `")
                to.words("this `vin` is written at the dimension `")
                to.words("this `vproj` is written at the dimension `")
                written,
                written,
                written,
                written.body(to);
                written.may_mention_only(to);
                written.may_mention_only(to);
                written.mentions(to);
                written.mentions(to);
                written.telescope(to);
                written.the_subtype_under_the_binder(to);
                written.the_subtype_under_the_binder(to);
                }
                }
                }
                }
                };
                };
            );
            .clause(&self.family)
            .list(&self.dimensions, ", ", |to, d| {
            .term(&self.face)
            .words(
            .words(" [ ")
            .words(" ↦ ");
            _ => unreachable!("only a variant `of ItsOwn` is asked"),
            Family::AsPrinted { .. } => to.words("…"),
            Family::AsPrinted { term } => !term.part().print().contains(' '),
            Family::AsPrinted { term } => to.print_of(term),
            Family::AsWritten { .. } => to.quoted(&self.body),
            Family::AsWritten { text } => !text.text().is_some_and(|text| text.contains(' ')),
            Family::AsWritten { text } => to.quoted(text),
            Finding::BuildingProjectionFunctionsMetALimit { met } => {
            Finding::DeadFaceOfAnExtensionType { face } => {
            Finding::DerivedDefinitionAtTooLargeALevel {
            Finding::DerivedDefinitionMetALimit {
            Finding::ElaborationMetALimit { met, stopped } => stopped.word(to, *met),
            Finding::EmptySystemAtAPartialType { needed } => {
            Finding::EmptySystemWhereOneMustBeDefined { needed } => {
            Finding::FaceMentionsACofibrationVariable { written } => {
            Finding::FaceMentionsAnOuterDimension {
            Finding::FacesDoNotCoverAPartialType { needed } => {
            Finding::FacesDoNotCoverBranchesOfAPartialType { needed, bare } => {
            Finding::FacesDoNotCoverTheContext { together } => {
            Finding::FacesDoNotCoverWhereOneMustBeDefined { needed } => {
            Finding::HcomInAPretype {
            Finding::PreparingTheDerivedDefinitionsMetALimit {
            Finding::RefusedByTheKernel { refused, .. } => refused.kind,
            Finding::RefusedByTheKernel { refused, whose } => {
            Finding::VinAtAnotherDimension {
            Finding::VprojAtAnotherDimension {
            needs(to, needed);
            to.name(d);
            to.words("(");
            to.words(")");
            to.words("`").term(needed).words("` already holds and ");
            to.words("the cofibration of the expected partial type already holds, so this system must be defined everywhere here");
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
            }
            }
            }
            }
            }
            }
            }
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            })
        .name(definition)
        .not_yet(sentence);
        .term(needed)
        .words("] → …` needs this system defined");
        .words("` generated from this declaration was refused");
        /// the arena or the stack while the term is built, the limit's own sentence and nothing before it
        /// the branches on all of which no face holds
        /// the declaration's sorts: several, of a `mutual` block
        /// the dimension; none: antt finds no name for it, and calls it `k`
        /// the faces' disjunction
        /// the formula has a `∀`, and mentions the dimension once that is eliminated
        /// the limit's own sentence, and after it which comparison was under way
        /// what the kernel said
        /// what was said of it: by the kernel, where it stood and the limit's own sentence; by the code that builds the definition, which counts the nodes that it makes against the step limit; or, of
        /// which limit, if the refusal named it
        /// which limit, if the refusal named it
        /// whose the open levels are that the sentence shows, and the variables that the text at the place cannot write, and which definitions among its terms have holes
        /// ψ
        /// ψ
        /// ψ
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        after_a_forall: bool,
        bare: Vec<ShownTerm>,
        definition: Box<NamedItem>,
        definition: Box<NamedItem>,
        expected: ShownTerm,
        if !one_word {
        if !one_word {
        let one_word = match self {
        limit: Option<Limit>,
        limit: Option<Limit>,
        match self {
        match self {
        match self {
        match self.family {
        met: LimitMet,
        met: LimitMet,
        needed: Option<ShownTerm>,
        needed: Option<ShownTerm>,
        needed: ShownTerm,
        needed: ShownTerm,
        needed: ShownTerm,
        None => {
        of_the_type: ShownTerm,
        of_the_type: ShownTerm,
        only_lines: Option<OnlyLines>,
        outer: Option<NamedItem>,
        refused: Box<Refused>,
        self.body(to);
        self.telescope(to);
        sentence: Box<NotYet>,
        sentence: Box<NotYet>,
        sentence: Box<NotYet>,
        Some(needed) => {
        sorts: Vec<NamedItem>,
        stopped: Box<WhereATaskStopped>,
        super::resource_limit::quotes_the_sentence_of(to, self.limit);
        to.list(&self.dimensions, " ", |to, d| {
        to.not_yet(&self.sentence);
        to.words(" : 𝕀) → (")
        to.words(" ])");
        to.words("(");
        to.words("; an extension type's faces may mention only its own bound dimension(s) ")
        to.words("the face `").term(&self.face).words("` mentions ");
        together: ShownTerm,
        whose: Reason,
        written: Box<FaceOfAnExtensionType>,
        written: Box<FaceOfAnExtensionType>,
        written: ShownTerm,
        written: ShownTerm,
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
    /// "(i j : 𝕀) → (A [ φ ↦ u ])", without the mark that opens it.
    /// "i j"
    /// "the face `φ` mentions "
    /// A
    /// A `vin` is written at another dimension than the V type that it is checked against has. The error's place is the dimension.
    /// A `vproj` is written at another dimension than the V type of what it projects from has. The error's place is the dimension.
    /// A definition that antt derives for a `data` declaration met a limit, as it was built or as the kernel checked it. The type and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    /// A face of an extension type mentions a cofibration variable. The error's place is the face's formula.
    /// A face of an extension type mentions a dimension that is bound outside the type. The error's place is the face's formula.
    /// A face of an extension type, over its own dimensions alone, can never hold. The error's place is the face's formula.
    /// A limit was met while a `data` declaration was read for the definitions that antt derives from it, before any of them was built. The type and its constructors are admitted, and nothing is
    /// A limit was met while a declaration was elaborated. antt could not tell whether the text is right. The error's place is the declaration's name, or the value of an `open` line.
    /// A limit was met while a record's projection functions were built. The record and its fields are admitted, and no projection function is. The error's place is the record's name.
    /// An `hcom` is checked against a pretype.
    /// and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    /// antt's print of it, where another front end built the tree: that front end's words set into antt's spelling would be neither language
    /// derived. The error's place is the type's name.
    /// If `stopped` has fewer steps than `met`, the kernel's check met the step limit first, and `stopped` tells of a second elaboration, which was cut short.
    /// In brackets unless it is one word, so that the proposed spellings are read as they are written.
    /// Of a variant that is declared `of ItsOwn`.
    /// the author's own text
    /// The empty system stands at a partial type `[ψ] → A` whose ψ does not hold already.
    /// The empty system stands at a partial type `[ψ] → A` whose ψ holds already.
    /// The faces of a system at a partial type `[ψ] → A` do not cover some of the several branches of ψ.
    /// The faces of a system at a partial type `[ψ] → A` do not cover ψ, which has one branch.
    /// The faces of a system at a partial type `[ψ] → A` whose ψ holds already do not cover the context.
    /// The faces of a system that stands as a term or as a type do not cover the context.
    /// The kernel refuses a definition that antt derives for a `data` declaration, because it stands at too large a universe level: the derived definitions stand a level above the type. The type
    /// The kernel refuses a term or a declaration, or meets a limit while it checks one. The error's place is the part that the kernel names, if it names one that stands in the text.
    /// the kernel's kind, which is the error's too
    /// the limit that was met, if the refusal names one
    /// the terms that the sentence shows, in its order; none where the refusal was printed before it reached the elaborator, as that of a whole declaration is
    /// u, as its author wrote it. (Where another front end built the tree, the sentence leaves it as `…`: see [`Family::AsPrinted`].)
    /// u, or `…` where the family is antt's print: the proposed spellings hold none of another front end's words.
    /// What an extension type's faces may mention, after what this one does.
    /// what the kernel says, with what antt added where it received the refusal, such as where a limit was met
    /// ī
    /// φ
    AsPrinted { term: ShownTerm },
    AsWritten { text: Quoted },
    BuildingProjectionFunctionsMetALimit = "building-projection-functions-met-a-limit" of ResourceLimit {
    DeadFaceOfAnExtensionType = "dead-face-of-an-extension-type" of ExtBoundaryScope { face: ShownTerm },
    DerivedDefinitionAtTooLargeALevel = "derived-definition-at-too-large-a-level" of LevelTooLarge {
    DerivedDefinitionMetALimit = "derived-definition-met-a-limit" of ResourceLimit {
    ElaborationMetALimit = "elaboration-met-a-limit" of ResourceLimit {
    EmptySystemAtAPartialType = "empty-system-at-a-partial-type" of CofibrationNotEntailed {
    EmptySystemWhereOneMustBeDefined = "empty-system-where-one-must-be-defined" of CofibrationNotEntailed {
    FaceMentionsACofibrationVariable = "face-mentions-a-cofibration-variable" of ExtBoundaryScope {
    FaceMentionsAnOuterDimension = "face-mentions-an-outer-dimension" of ExtBoundaryScope {
    FacesDoNotCoverAPartialType = "faces-do-not-cover-a-partial-type" of CofibrationNotEntailed {
    FacesDoNotCoverBranchesOfAPartialType = "faces-do-not-cover-branches-of-a-partial-type" of CofibrationNotEntailed {
    FacesDoNotCoverTheContext = "faces-do-not-cover-the-context" of CofibrationNotEntailed {
    FacesDoNotCoverWhereOneMustBeDefined = "faces-do-not-cover-where-one-must-be-defined" of CofibrationNotEntailed {
    fn body(&self, to: &mut Wording) {
    fn kind_that_it_holds(&self) -> antt_terms::ErrorKind {
    fn may_mention_only(&self, to: &mut Wording) {
    fn mentions(&self, to: &mut Wording) {
    fn telescope(&self, to: &mut Wording) {
    fn the_subtype_under_the_binder(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    HcomInAPretype = "hcom-in-a-pretype" of NotKan {
    match needed {
    PreparingTheDerivedDefinitionsMetALimit = "preparing-the-derived-definitions-met-a-limit" of ResourceLimit {
    pub body: Quoted,
    pub dimensions: Vec<NamedItem>,
    pub face: ShownTerm,
    pub family: Family,
    pub kind: antt_terms::ErrorKind,
    pub limit: Option<Limit>,
    pub sentence: NotYet,
    pub shows: Vec<ShownTerm>,
    RefusedByTheKernel = "refused-by-the-kernel" of ItsOwn {
    to.words(" — the type and its constructors are admitted, but nothing is derived for it (no congruences, `NoConfusion` or `Below`), so matches that need injectivity or disjointness of its constructors, and structural calls more than one constructor deep, will not elaborate: ")
    to.words("the definition `")
    to.words("the expected type `[")
    VinAtAnotherDimension = "vin-at-another-dimension" of ExpectedVType {
    VprojAtAnotherDimension = "vproj-at-another-dimension" of TypeMismatch {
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
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `KernelRejected`: what the ELABORATOR refuses ahead of the kernel, under the kernel's own kinds, so that the refusal stands at the text that is at fault and not at the whole term; and because
//! the elaborator may evaluate a term before the kernel has checked it. The kernel's own refusals are here too, under whichever kind each has (`of ItsOwn`):
//! their sentences are still words.
/// "the definition `N.NoConfusion` generated from this declaration was refused"
/// "the expected type `[ψ] → …` needs this system defined"
/// A face `φ ↦ u` of an extension type `(ī : 𝕀) → A [ … ]`, with what the sentence needs to propose other spellings.
/// A refusal of the kernel's own.
/// That ψ holds already, and what follows of it.
/// The family of an extension type, as a sentence sets it into a spelling that it proposes.
/// What follows from it, and what was said.
/// What is found.
fn holds_already(to: &mut Wording, needed: &Option<ShownTerm>) {
fn needs(to: &mut Wording, needed: &ShownTerm) {
fn nothing_is_derived(to: &mut Wording, sentence: &NotYet) {
fn the_definition_was_refused(to: &mut Wording, definition: &NamedItem) {
impl FaceOfAnExtensionType {
impl Finding {
impl Worded for Family {
impl Worded for Finding {
impl Worded for Refused {
pub enum Family {
pub enum Finding in KernelRejected {
pub struct FaceOfAnExtensionType {
pub struct Refused {
shaped! {
shaped! {
shaped! {
shaped! {
use crate::elab::error::{Limit, LimitMet};
use super::at_a_limit::WhereATaskStopped;
use super::clauses::OnlyLines;
use super::reason::Reason;
use super::{NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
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
}
}
}
}
}
}
}
