// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedType`: something stands where a type is read, and is none.

use super::clauses::{BinderSort, OnlyLines};
use super::matches::{Asked, Of};
use super::reason::{Reason, Sortless};
use super::{NamedItem, Quoted, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ExpectedType {
    /// An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof.
    ArgumentOfAPrintedBlank = "argument-of-a-printed-blank" {
        /// the blank, as it is written
        blank: Quoted,
        argument_is: BinderSort,
    },
    /// The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe.
    ArgumentOfARecursiveFieldInNoUniverse = "argument-of-a-recursive-field-in-no-universe" {
        argument: Option<NamedItem>,
        argument_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The `B` of a V type `V r A B e` lies in no universe.
    BOfAVTypeInNoUniverse = "b-of-a-v-type-in-no-universe" {
        b_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts.
    BaseOfASubtype = "base-of-a-subtype" { base_is: BinderSort },
    /// `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized.
    BinderSortAsATerm = "binder-sort-as-a-term" { written: BinderSort },
    /// A function type's codomain is one of the binder sorts.
    CodomainOfAFunctionType = "codomain-of-a-function-type" { codomain_is: BinderSort },
    /// A cofibration stands where a term's type is synthesized.
    CofibrationAsATerm = "cofibration-as-a-term",
    /// A component of `×`, or a field's type in `record { … }`, lies in no universe.
    ComponentInNoUniverse = "component-in-no-universe" {
        /// it is a field's type in `record { … }`; else a component of `×`
        labeled: bool,
        component_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe.
    FamilyOfAnExtensionTypeInNoUniverse = "family-of-an-extension-type-in-no-universe" {
        family_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of a constructor's field that is not recursive lies in no universe.
    FieldOfAConstructorInNoUniverse = "field-of-a-constructor-in-no-universe" {
        field: Option<NamedItem>,
        field_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of a field of a `record` declaration lies in no universe.
    FieldOfARecordInNoUniverse = "field-of-a-record-in-no-universe" {
        field: NamedItem,
        field_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of an index of a `data` declaration lies in no universe.
    IndexInNoUniverse = "index-in-no-universe" {
        index: Option<NamedItem>,
        index_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A `let` binds a dimension, a cofibration or a proof.
    LetBindsABinderSort = "let-binds-a-binder-sort" {
        binds: BinderSort,
        /// the `let`'s annotation says so; else its value's type does
        annotated: bool,
    },
    /// The line of a `coe` is a line of types that lie in no universe.
    LineOfACoeInNoUniverse = "line-of-a-coe-in-no-universe" {
        line_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The line of a `com` is a line of types that lie in no universe.
    LineOfAComInNoUniverse = "line-of-a-com-in-no-universe" {
        line_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The result type of a match is a pretype: it lies in no universe, so that no motive can be stated for it (the matches specification, 5.1, 15.4).
    MatchGoalIsAPretype = "match-goal-is-a-pretype" {
        of: Box<Of>,
        /// the result type
        goal: ShownTerm,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Box<Asked>,
    },
    /// A term stands where a type is read, and its own type is no universe.
    NotAType = "not-a-type" { term: ShownTerm, actual: ShownTerm, reason: Reason },
    /// The type of a parameter of a `data` or `record` declaration lies in no universe.
    ParameterInNoUniverse = "parameter-in-no-universe" {
        parameter: Option<NamedItem>,
        parameter_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A parameter that the declarations of a `mod _` block share lies in no universe, and a `data` or `record` declaration stands among them, whose parameter it becomes.
    ParameterOfABlockInNoUniverse = "parameter-of-a-block-in-no-universe" {
        parameter: Option<NamedItem>,
        parameter_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A declared signature is one of the binder sorts.
    SignatureIsABinderSort = "signature-is-a-binder-sort" { signature_is: BinderSort },
    /// What stands after the colon of a `data` declaration does not end in `Type ℓ`. The error's place is what it ends in.
    TypeOfADataDeclarationEndsOtherwise = "type-of-a-data-declaration-ends-otherwise",
    /// What stands after the colon of a `record` declaration is not `Type ℓ`.
    TypeOfARecordDeclarationIsNoUniverse = "type-of-a-record-declaration-is-no-universe",
    /// The type of an `axiom` is a pretype. The error's place is the type as it is written.
    TypeOfAnAxiomIsAPretype = "type-of-an-axiom-is-a-pretype" {
        axiom: NamedItem,
        /// The type is a pretype as it is written. Else it becomes one only with the parameters of the `mod _` blocks around the axiom, which lead it.
        as_written: bool,
    },
    /// What follows the `in` of an `unfold … in` that is read as a type is in no universe.
    UnfoldInOfNoType = "unfold-in-of-no-type" {
        /// `None`: it is a pretype
        sort: Option<BinderSort>,
    },
}
}

/// How the type of lines is written, if lines are all that is in the way.
fn and_only_lines(to: &mut Wording, only_lines: &Option<OnlyLines>) {
    if let Some(only) = only_lines {
        to.clause(only);
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::ArgumentOfAPrintedBlank { .. } => {
                to.words("an argument of a printed blank such as `?0` has to be a variable or a term; this is a dimension, cofibration or proof in another form")
                    .advice()
                    .words("leave this argument out");
            }
            Finding::ArgumentOfARecursiveFieldInNoUniverse { only_lines, .. } => {
                to.words("an argument type of a recursive field must be a type in some `Type ℓ`");
                and_only_lines(to, only_lines);
            }
            Finding::BOfAVTypeInNoUniverse { only_lines, .. } => {
                to.words("the B of a V type must be a type (in some `Type ℓ`), not a pretype");
                and_only_lines(to, only_lines);
