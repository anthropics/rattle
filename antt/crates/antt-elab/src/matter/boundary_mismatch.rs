// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `BoundaryMismatch`: two things that must be equal on a face are not: a term and the boundary that its type gives it, or two parts of one former where both hold.

use super::clauses::{
    Beneath, Former, PairThatWaited, PrintingMetALimit, UnnamedHypotheses, Waited,
};
use super::matches::{Asked, ComparedAt, CubeOrigin, Entry, Form, Hypothesis, HypothesisOf, Of};
use super::reason::{self, Reason};
use super::{NamedItem, NotYet, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in BoundaryMismatch {
    /// A comparison that a boundary rests on, and of which its maker's description does not speak (there is none, or it is an equation of levels or of universes met under a described one), had
    /// to wait for a metavariable, and failed once that was solved. The error's place is where the comparison was made.
    BoundaryConditionFailedAfterWaiting = "boundary-condition-failed-after-waiting" {
        pair: Box<PairThatWaited>,
        /// the solver's
        reason: Reason,
        waited: Box<Waited>,
    },
    /// In a pair that is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`, the cap is not a side coerced back along the type's tube.
    CapOfAPairAtACompositeType = "cap-of-a-pair-at-a-composite-type" {
        /// the side's face
        face: ShownTerm,
        want: ShownTerm,
        got: ShownTerm,
        reason: Reason,
    },
    /// What is checked against an extension (path) type differs, on a face, from what the type requires there.
    DiffersFromTheBoundaryOfItsExtensionType = "differs-from-the-boundary-of-its-extension-type" {
        /// the binders beneath which all the terms stand, if there are any
        beneath: Option<Box<Beneath>>,
        face: ShownTerm,
        /// what is checked, as the caller names it: "this λ's body", "the `loop` case"
        what: Box<NotYet>,
        got: ShownTerm,
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A term that is checked into a cubical subtype, `A [φ ↦ u]`, differs from `u` on a face.
    DiffersFromTheFacesOfItsSubtype = "differs-from-the-faces-of-its-subtype" {
        face: ShownTerm,
        got: ShownTerm,
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A case of a path constructor, or a clause that writes the dimensions of an extension type, gives on a face of those dimensions another value than is demanded there: what the clauses give at
    /// the face's end point, or what the result type's boundary says (the matches specification, 14.5).
    MatchFaceNotMet = "match-face-not-met" {
        of: Box<Of>,
        /// what brought the dimension in
        cube: CubeOrigin,
        /// whether the cube is a copy, and which rule bound it again
        copied_by: Option<Box<Asked>>,
        /// the face, as a cofibration
        face: ShownTerm,
        /// what the case gives on the face, and what is demanded there
        compared: Box<ComparedAt>,
        /// what the case binds: the constructor's fields, and its dimensions
        entries: Vec<Entry>,
        /// the hypotheses of the recursion that the two values show
        hypotheses: Vec<Hypothesis>,
        /// where the two values show the proofs of the match's index equations, or `moved` holds: what is said of that (boxed: a finding has a largest size)
        under_equations: Option<Box<UnderEquations>>,
    },
    /// Two parts of one former, two tubes or two faces, differ where both hold.
    PartsDisagree = "parts-disagree" {
        former: Former,
        /// where both hold; none: the context gives it already
        face: Option<ShownTerm>,
        /// the earlier part's face; none: the context gives it already
        earlier: Option<ShownTerm>,
        got: ShownTerm,
        /// the earlier part
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// Two things that must be equal on a face are not, and a limit was met while antt made the two values ready to print: so the refusal does not show them.
    PrintingTheTwoValuesMetALimit = "printing-the-two-values-met-a-limit" {
        face: ShownTerm,
        compared: ComparedOnAFace,
        cut_short: Box<PrintingMetALimit>,
    },
    /// The second component of a `vin` is not its type's equivalence applied to the first. The error's place is the second component.
    SecondComponentOfAVin = "second-component-of-a-vin" {
        /// the equation under which the two are compared, `r = 0`
        face: ShownTerm,
        want: ShownTerm,
        got: ShownTerm,
        reason: Reason,
    },
    /// In a pair that is checked against a composite type, two sides differ where both their faces hold.
    SidesOfAPairAtACompositeTypeDisagree = "sides-of-a-pair-at-a-composite-type-disagree" {
        face: ShownTerm,
        earlier: ShownTerm,
        got: ShownTerm,
        /// the earlier side
        want: ShownTerm,
        reason: Reason,
    },
    /// A text at `[φ ∨ ψ] → A`, which is elaborated once under each alternative, comes out differently under two of them where both hold.
    TextDiffersBetweenAlternatives = "text-differs-between-alternatives" {
        /// where both hold; none: the context gives it already
        face: Option<ShownTerm>,
        /// the earlier alternative
        earlier: ShownTerm,
        got: ShownTerm,
        /// the text as it is elaborated under the earlier alternative
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A tube of a composition does not start at the cap.
    TubeDoesNotStartAtTheCap = "tube-does-not-start-at-the-cap" {
        former: Former,
        /// the tube's face
        face: ShownTerm,
        got: ShownTerm,
        /// where the tube starts: `j = r` by the tube's own binder, or `r` alone if it names none
        start: ShownTerm,
        /// the cap
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
}
}

shaped! {
/// What a case gives at a face and what is wanted there, both taken with the match's index equations proved by `refl`. As they are compared the two are functions of
/// those proofs, and are printed as that machinery.
pub enum Plainly {
    /// the two are then printed differently, and otherwise than they are quoted
    Differ {
        /// what the case gives on the face
        found: ShownTerm,
        /// what is demanded there
        required: ShownTerm,
        /// `required` holds a form that is not known to print as it is written: an abstraction over a dimension, an item with an implicit argument, a projection, a tuple. The sentence says so.
        in_antts_notation: bool,
    },
    /// the two are then printed alike: as they are compared they differ in the equations' proofs alone
    PrintedAlike { both: ShownTerm },
}
}

shaped! {
/// Of a face's refusal at an indexed type.
pub struct UnderEquations {
    /// the names under which the two values show the equations' proofs
    pub proofs: Vec<NamedItem>,
    /// the two values in plain terms, where that says more than the two as they are quoted
    pub plainly: Option<Plainly>,
    /// the end point is an `fcoe` or an `hcom`, the two values show a hypothesis, and no motive is written: the advice names a motive and a variable index
    pub moved: bool,
}
}

shaped! {
/// Which two things were compared on a face.
pub enum ComparedOnAFace {
    /// a tube of a composition, which is written under `former`, and the cap
    PartAndTheCap { former: Former },
    /// a tube, a face or a part of what is written under `former`, and an earlier one of the same
    PartAndAnEarlierPart { former: Former },
    /// a term that is checked into a cubical subtype, and what the type requires
    TermAndTheFacesOfItsSubtype,
    /// What is checked against an extension (path) type, and what the type requires.
    WhatMeetsTheBoundaryOfItsExtensionType {
        /// what is checked, as the caller names it: "this λ's body", "the `loop` case"
        what: NotYet,
    },
}
}

impl Worded for ComparedOnAFace {
    /// "this tube does not agree with the cap"
    fn word(&self, to: &mut Wording) {
        use super::SideIs;
        let part = |former: &Former| SideIs::ThisPartOf {
            former: former.clone(),
        };
        let agree = " does not agree with ";
        match self {
            ComparedOnAFace::PartAndTheCap { former } => {
                to.words(part(former).words())
                    .words(agree)
                    .words(SideIs::TheCap.words());
            }
            ComparedOnAFace::PartAndAnEarlierPart { former } => {
                let earlier = SideIs::EarlierPartOf {
                    former: former.clone(),
                };
                to.words(part(former).words())
                    .words(agree)
                    .words(earlier.words());
            }
            ComparedOnAFace::TermAndTheFacesOfItsSubtype => {
                to.words("this term")
                    .words(agree)
                    .words("what the type requires");
            }
            ComparedOnAFace::WhatMeetsTheBoundaryOfItsExtensionType { what } => {
                to.not_yet(what)
                    .words(agree)
                    .words("what the type requires");
            }
        }
    }
}

/// What follows the reason of a comparison that had to wait: the remark on that, and then what is said after it.
fn if_it_waited(to: &mut Wording, waited: &Option<Box<Waited>>) {
    if let Some(waited) = waited {
        to.words(" (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position)")
            .clause(&waited.shown)
            .clause(&waited.holed);
    }
}

fn ticked(to: &mut Wording, term: &ShownTerm) {
    to.words("`").term(term).words("`");
}

/// "where `φ` ", if the face is told.
fn here(to: &mut Wording, face: &Option<ShownTerm>) {
    if let Some(face) = face {
        to.words("where ");
        ticked(to, face);
        to.words(" ");
    }
}

/// The mark that closes the second term, " there" if the face is told, and the hypotheses that no pattern names.
fn there(to: &mut Wording, face: &Option<ShownTerm>, unnamed: &UnnamedHypotheses) {
    to.words("`");
    if face.is_some() {
        to.words(" there");
    }
    to.clause(unnamed);
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BoundaryConditionFailedAfterWaiting {
                pair,
                reason,
                waited,
            } => {
                to.words("a boundary condition checked at this position does not hold once a metavariable it depended on was solved: ")
                    .clause(&**pair);
                match pair.said_once(reason) {
                    Some(stand_for) => {
                        to.words(" — these universe levels cannot be made equal");
                        super::reason::where_the_levels(to, stand_for);
                    }
                    None => {
                        to.clause(reason);
                    }
                }
                to.words(" (the two sides as the solver recorded them, either way round)")
                    .clause(&waited.shown)
                    .clause(&waited.holed);
            }
            Finding::CapOfAPairAtACompositeType {
                face,
                want,
                got,
                reason,
            } => {
                to.words("where ");
                ticked(to, face);
                to.words(
                    ", the cap of this pair must be its side coerced back along the type's tube, ",
                );
                ticked(to, want);
                to.words(", but it is ");
                ticked(to, got);
                to.clause(reason);
            }
            Finding::DiffersFromTheBoundaryOfItsExtensionType {
                beneath,
                face,
                what,
                got,
