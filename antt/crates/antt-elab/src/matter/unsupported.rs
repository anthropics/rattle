// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Unsupported`: a form that antt refuses by design. A form that is to be built belongs in [`super::not_yet_supported`].

use super::matches::{Entry, Of};
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in Unsupported {
    /// An implicit binder `{x : A}` stands in a function type that is no leading part of a declared signature.
    ImplicitBinderInsideAType = "implicit-binder-inside-a-type" {
        /// the binder's name, as it is written
        binder: Option<NamedItem>,
    },
    /// The type of a parameter or an index of a `data` declaration mentions a type of the same `mutual` block.
    InductionInduction = "induction-induction" {
        /// the type that is named
        member: NamedItem,
    },
    /// A constructor pattern or a tuple pattern stands at an argument whose type is a pretype, a cubical subtype say (the matches specification, 15.5).
    MatchPatternAtAPretype = "match-pattern-at-a-pretype" {
        of: Box<Of>,
        /// the argument at which the pattern stands
        entry: Box<Entry>,
    },
    /// `discrete_by_fields` of a sort is named, which reaches a recursive field that is a function.
    NoDecisionOverAFunctionField = "no-decision-over-a-function-field" { sort: NamedItem },
    /// A pattern names a constructor of the group of declarations that is being declared.
    PatternOnAConstructorBeingDeclared = "pattern-on-a-constructor-being-declared",
    /// A member of the group being elaborated is named where that is no structural call, and no target of a constructor's field.
    RefersToItsOwnDeclarationGroup = "refers-to-its-own-declaration-group" { member: NamedItem },
    /// A type that is read once under each of several faces comes out differently, and the readings disagree where two faces meet. (The two may print alike: what differs may be an implicit argument, which is not printed.)
    TypeDiffersUnderTheFaces = "type-differs-under-the-faces" {
        /// as it comes out under the first face
        one: ShownTerm,
        /// as it comes out under the first face that gives another
        other: ShownTerm,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::ImplicitBinderInsideAType { binder } => {
                to.words(match binder.as_ref().is_some_and(NamedItem::is_instance) {
                    true => "an instance binder `⦃x : A⦄`",
                    false => "an implicit binder `{x : A}`",
                })
                .words(" may stand only in the leading telescope of a declared type — the signature of a definition, a `where` function or a constructor, the type of a declared record's field — or among the parameters of `data`, `record` or `mod _`, or the indices of `data`; inside another type write `(x : A)` (implicitness is not part of a type)");
            }
            Finding::InductionInduction { member } => {
