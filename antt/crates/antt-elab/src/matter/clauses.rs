// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses that findings of more than one kind hold, and that are no part of a reason ([`super::reason`]). This file is the home of no kind.

use super::reason::{Reason, StandsFor};
use super::{MetaName, NamedItem, NotYet, ShownLevel, ShownTerm, Worded, Wording};
use crate::elab::error::LimitMet;

shaped! {
/// One of the three sorts that may only be a binder's domain. None of them is a type.
pub enum BinderSort {
    /// `𝕀`, the interval
    Interval,
    /// `𝔽`, the cofibrations
    Cofibrations,
    /// `[φ]`, the proofs of a cofibration
    Proofs,
}
}

shaped! {
/// What a tube or a face was written under (`unify::Former`).
pub enum Former {
    /// an `hcom`, whose parts are tubes
    Hcom,
    /// a `com`, whose parts are tubes
    Com,
    /// a system, whose parts are faces
    System,
    /// a cubical subtype, whose parts are faces
    Subtype,
    /// an extension type, whose parts are faces
    ExtensionType,
    /// no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch
    PartialElement,
}
}

impl Former {
    /// "an `hcom`", "a system": with its article.
    pub(super) fn with_article(&self, to: &mut Wording) {
        to.words(match self {
            Former::Hcom => "an `hcom`",
            Former::Com => "a `com`",
            Former::System => "a system",
            Former::Subtype => "a cubical subtype",
            Former::ExtensionType => "an extension type",
            Former::PartialElement => "a partial element",
        });
    }

    /// What one of its parts is called.
    pub(super) fn part(&self, to: &mut Wording) {
        to.words(match self {
            Former::Hcom | Former::Com => "tube",
            Former::System | Former::Subtype | Former::ExtensionType => "face",
            Former::PartialElement => "part",
        });
    }
}

shaped! {
/// How a binder is written that is not explicit.
pub enum NotExplicit {
    /// `{x : A}`
    Implicit,
    /// `⦃x : A⦄`
    Instance,
    /// `[φ]`, the proofs of a cofibration
    Proofs,
}
}

shaped! {
/// What alone makes a type a pretype, where that is functions from `𝕀`: the refusal then says how the type of lines is written (`elab::only_lines`).
pub enum OnlyLines {
    /// functions from `𝕀`
    Lines,
    /// functions from `𝕀` into a subtype with no faces
    LinesIntoASubtypeWithNoFaces,
}
}

shaped! {
/// The operator of a section, where antt holds its name, `◌+◌`: a `mod _` parameter's it does not. Said as "`◌+◌`", or as "this operator".
pub struct Operator(pub Option<NamedItem>);
}

shaped! {
/// A metavariable that is not determined yet, and that a refusal is about: `?3 (the implicit argument {A} of `f`)`. (It has no line and column: some of these refusals are
/// caught, and the check waits, so they are made in right texts too, and a line and a column are read off the whole text.)
pub struct Open {
    pub shown_as: MetaName,
    pub stands_for: StandsFor,
    /// the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`
    pub introduced_at: crate::span::Span,
}
}

shaped! {
/// A type that is, or waits for, a metavariable not determined yet, with what decides it (`Elab::undetermined_as_data`).
pub struct Undetermined {
    pub which: Open,
    /// what it waits for, if it stands in for a term that waits for its type
    pub waits_for: Option<Open>,
    /// the edit that decides it, or what it waits for
    pub decided_by: NotYet,
}
}

shaped! {
/// The kernel's refusal of something that a tactic built, as the tactic's own finding quotes it ([`crate::tactic::KernelSaid::found`]).
pub struct KernelsRefusal {
    /// the kernel's sentence
    pub sentence: NotYet,
    /// whose the variables and unknowns are that the sentence shows and the text at the place cannot write
    pub whose: Reason,
}
}

shaped! {
/// The first thing in a term that is not determined yet (`meta::Undetermined`).
pub enum FirstOpen {
    /// a metavariable
    Metavariable { which: Box<Open> },
    /// a level metavariable
    Level {
        shown_as: MetaName,
        stands_for: NotYet,
        /// the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`
        introduced_at: crate::span::Span,
    },
}
}

/// The advice of a refusal of a tuple pattern at a record.
pub(super) fn a_record_is_taken_apart_so(to: &mut Wording) {
    to.advice().words(
        "bind a name and project its fields, or write a record's pattern, `record { f = a; .. }`",
    );
}

/// After a record type has been quoted: the labels of all its fields. `wanted`: as for [`labels`].
pub(super) fn its_fields_are(to: &mut Wording, fields: &[NamedItem], wanted: Option<&NamedItem>) {
    match fields.is_empty() {
        true => to.words(" — it has no fields"),
        false => labels(to.words(" — its fields are "), fields, wanted),
    };
}

/// " (did you mean `f`?)", where `f` is the one of `fields` that is strictly nearest to `wanted`, if there is one.
pub(super) fn the_nearest_field(to: &mut Wording, fields: &[NamedItem], wanted: &NamedItem) {
    let labels = fields.iter().map(|field| (field.spelled(), field));
    if let Some((_, _, field)) = crate::nearest::nearest(wanted.spelled(), labels) {
        to.words(" (did you mean `").name(field).words("`?)");
    }
}

/// The labels of `fields`. `wanted`: the label that the refusal is about. Of many fields only those are then listed whose labels begin most like it.
pub(super) fn labels<'w>(
    to: &'w mut Wording,
    fields: &[NamedItem],
    wanted: Option<&NamedItem>,
) -> &'w mut Wording {
    const MOST: usize = 40;
    let mut listed: Vec<&NamedItem> = fields.iter().collect();
    if let Some(wanted) = wanted.filter(|_| fields.len() > MOST) {
        let alike = |field: &&NamedItem| {
            let pairs = field.spelled().chars().zip(wanted.spelled().chars());
            std::cmp::Reverse(pairs.take_while(|(a, b)| a == b).count())
        };
        listed.sort_by_key(alike);
        listed.truncate(MOST);
    }
    to.list(&listed, ", ", |to, field| {
        to.words("`").name(field).words("`");
    });
    if listed.len() < fields.len() {
        let more = (fields.len() - listed.len()) as u64;
        to.words(", and ").number(more).words(" more");
    }
    to
}

/// `n` names of dimensions for a message's example: `i j k i3 …`.
pub(super) fn dimension_names(to: &mut Wording, n: usize) {
    for x in 0..n {
        if x > 0 {
            to.words(" ");
        }
        match x {
            0 => to.words("i"),
            1 => to.words("j"),
            2 => to.words("k"),
            _ => to.words("i").number(x as u64),
        };
    }
}

impl Worded for FirstOpen {
    fn word(&self, to: &mut Wording) {
        match self {
            FirstOpen::Metavariable { which } => {
                to.clause(&**which);
            }
            FirstOpen::Level {
                shown_as,
                stands_for,
                ..
            } => {
                to.meta(shown_as).words(" (").not_yet(stands_for).words(")");
            }
        }
    }
}

impl Worded for Operator {
    fn word(&self, to: &mut Wording) {
        match &self.0 {
            Some(named) => to.words("`").name(named).words("`"),
            None => to.words("this operator"),
        };
    }
}

impl Worded for OnlyLines {
    fn word(&self, to: &mut Wording) {
