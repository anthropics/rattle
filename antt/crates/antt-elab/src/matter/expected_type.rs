





                        false => "component of `×`",
                        Sortless::Cofibrations => "the sort of cofibrations `𝔽`",
                        Sortless::Interval => "the interval `𝕀`",
                        Sortless::Pretype => "a pretype",
                        Sortless::Proofs => "a proof sort `[φ]`",
                        true => "field's type in `record { … }`",
                    "`coe` needs a line of types in some `Type ℓ` (a Kan type), not a pretype",
                    "`com` needs a line of Kan types (in some `Type ℓ`); this line is a pretype",
                    "a data declaration's type is its index telescope (if any) ending in `Type ℓ`",
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .clause(reason);
                    .term(actual)
                    .term(goal)
                    .term(term)
                    .words(" must be a type in some `Type ℓ`");
                    .words("; for a cube in a pretype (a cubical subtype, a partial type) write the line into it, parenthesized and with no system after it — `(i : 𝕀) → (K [ φ ↦ u ])` — which is itself a pretype");
                    .words("` has type `")
                    .words("`")
                    .words("`: it is a pretype (a cubical subtype, a function from a face, 𝕀 or 𝔽), and an eliminator's motive must land in a universe")
                    .words("leave this argument out");
                    .words("put the `unfold … in` around the parts of it that are types in some `Type ℓ`");
                    .words("take the arguments up to a Kan type as patterns, or name what is matched and take it apart in the body");
                    .words("write it where it is used");
                    .words(match family_is {
                    .words(match labeled {
                    false => "the parameters of the `mod _` blocks around an axiom lead its type, and with them the type of `",
                    to.clause(only);
                    to.words(" (the block's definitions may keep the parameter)");
                    to.words("if the type of lines is meant, write `(i : 𝕀) → A [ ]`; otherwise ");
                    true => "the type of the axiom `",
                    })
                    })
                );
                );
                );
                ..
                ..
                .name(axiom)
                .words("` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ`")
                .words(crate::elab::A_PRETYPE_IS);
                actual,
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                and_only_lines(to, only_lines);
                family_is,
                if !matches!(parameter_is, Sortless::Proofs) {
                if let Some(only) = only_lines {
                if only_lines.is_some() {
                labeled,
                only_lines,
                only_lines,
                only_lines,
                parameter_is,
                reason,
                term,
                to.advice();
                to.words(
                to.words(
                to.words(
                to.words("`unfold … in` stands for a constant of its own, which has to have a type; what follows `in` here is a pretype or a sort, which is in no universe")
                to.words("`𝕀`, `𝔽` and `[φ]` are not types; they may only be a function's domain");
                to.words("a ")
                to.words("a `let` binds a term of a type (or pretype), not a dimension, cofibration or proof")
                to.words("a cofibration is not a term; it may stand as the argument of a `(φ : 𝔽) →` function or in a face; an equation as a type is a path library's `a ≡ b`, a conjunction `A × B`, a sum a library's `A ⊎ B`");
                to.words("a constructor field's type must be a type in some `Type ℓ`");
                to.words("a cubical subtype's base `A` in `A [φ ↦ u]` must be a type or a pretype, not one of the binder sorts `𝕀`, `𝔽` and `[φ]`");
                to.words("a field's type must be a type in some `Type ℓ`");
                to.words("a function's codomain must be a type, not `𝕀`, `𝔽` or `[φ]`");
                to.words("a match cannot have the result type `")
                to.words("a parameter's type must be a type in some `Type ℓ`");
                to.words("a record declaration's type is `Type ℓ`");
                to.words("a signature must be a type, not `𝕀`, `𝔽` or `[φ]`");
                to.words("an argument of a printed blank such as `?0` has to be a variable or a term; this is a dimension, cofibration or proof in another form")
                to.words("an argument type of a recursive field must be a type in some `Type ℓ`");
                to.words("an extension type's family must be a type in some `Type ℓ` (a Kan type), and this one is ")
                to.words("an index type must be a type in some `Type ℓ` (no dimension or cofibration indices)");
                to.words("declare the data type or record outside the block");
                to.words("expected a type, but `")
                to.words("the B of a V type must be a type (in some `Type ℓ`), not a pretype");
                to.words("this parameter, which the declarations of its block share, becomes a parameter of the data or record declarations among them, and a data type's or record's parameter must be a type in some `Type ℓ` — a dimension, cofibration or pretype parameter cannot be one");
                to.words(match as_written {
                }
                }
                }
                })
            _ => None,
            Finding::ArgumentOfAPrintedBlank { .. } => {
            Finding::ArgumentOfARecursiveFieldInNoUniverse { only_lines, .. } => {
            Finding::BaseOfASubtype { .. } => {
            Finding::BinderSortAsATerm { .. } => {
            Finding::BOfAVTypeInNoUniverse { only_lines, .. } => {
            Finding::CodomainOfAFunctionType { .. } => {
            Finding::CofibrationAsATerm => {
            Finding::ComponentInNoUniverse {
            Finding::FamilyOfAnExtensionTypeInNoUniverse {
            Finding::FieldOfAConstructorInNoUniverse { only_lines, .. } => {
            Finding::FieldOfARecordInNoUniverse { only_lines, .. } => {
            Finding::IndexInNoUniverse { only_lines, .. } => {
            Finding::LetBindsABinderSort { .. } => {
            Finding::LineOfACoeInNoUniverse { only_lines, .. } => {
            Finding::LineOfAComInNoUniverse { only_lines, .. } => {
            Finding::MatchGoalIsAPretype { goal, .. } => {
            Finding::MatchGoalIsAPretype { of, .. } => Some(of),
            Finding::NotAType {
            Finding::ParameterInNoUniverse { only_lines, .. } => {
            Finding::ParameterOfABlockInNoUniverse {
            Finding::SignatureIsABinderSort { .. } => {
            Finding::TypeOfADataDeclarationEndsOtherwise => {
            Finding::TypeOfAnAxiomIsAPretype { axiom, as_written } => {
            Finding::TypeOfARecordDeclarationIsNoUniverse => {
            Finding::UnfoldInOfNoType { .. } => {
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
        /// `None`: it is a pretype
        /// it is a field's type in `record { … }`; else a component of `×`
        /// the `let`'s annotation says so; else its value's type does
        /// the blank, as it is written
        /// the result type
        /// The type is a pretype as it is written. Else it becomes one only with the parameters of the `mod _` blocks around the axiom, which lead it.
        /// which rule of the matches specification was asking, and which of its premises
        annotated: bool,
        argument: Option<NamedItem>,
        argument_is: BinderSort,
        argument_is: Sortless,
        as_written: bool,
        asked: Box<Asked>,
        axiom: NamedItem,
        b_is: Sortless,
        binds: BinderSort,
        blank: Quoted,
        component_is: Sortless,
        family_is: Sortless,
        field: NamedItem,
        field: Option<NamedItem>,
        field_is: Sortless,
        field_is: Sortless,
        goal: ShownTerm,
        index: Option<NamedItem>,
        index_is: Sortless,
        labeled: bool,
        line_is: Sortless,
        line_is: Sortless,
        match self {
        match self {
        of: Box<Of>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        only_lines: Option<OnlyLines>,
        parameter: Option<NamedItem>,
        parameter: Option<NamedItem>,
        parameter_is: Sortless,
        parameter_is: Sortless,
        sort: Option<BinderSort>,
        to.clause(only);
        }
        }
    /// `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized.
    /// A `let` binds a dimension, a cofibration or a proof.
    /// A cofibration stands where a term's type is synthesized.
    /// A component of `×`, or a field's type in `record { … }`, lies in no universe.
    /// A declared signature is one of the binder sorts.
    /// A function type's codomain is one of the binder sorts.
    /// A parameter that the declarations of a `mod _` block share lies in no universe, and a `data` or `record` declaration stands among them, whose parameter it becomes.
    /// A term stands where a type is read, and its own type is no universe.
    /// An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof.
    /// The `B` of a V type `V r A B e` lies in no universe.
    /// The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts.
    /// The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe.
    /// The line of a `coe` is a line of types that lie in no universe.
    /// The line of a `com` is a line of types that lie in no universe.
    /// The match this finding refuses, if it is a refusal by the compiler of matches (see [`super::Matter::of_a_match`]).
    /// The result type of a match is a pretype: it lies in no universe, so that no motive can be stated for it (the matches specification, 5.1, 15.4).
    /// The type of a constructor's field that is not recursive lies in no universe.
    /// The type of a field of a `record` declaration lies in no universe.
    /// The type of a parameter of a `data` or `record` declaration lies in no universe.
    /// The type of an `axiom` is a pretype. The error's place is the type as it is written.
    /// The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe.
    /// The type of an index of a `data` declaration lies in no universe.
    /// What follows the `in` of an `unfold … in` that is read as a type is in no universe.
    /// What stands after the colon of a `data` declaration does not end in `Type ℓ`. The error's place is what it ends in.
    /// What stands after the colon of a `record` declaration is not `Type ℓ`.
    ArgumentOfAPrintedBlank = "argument-of-a-printed-blank" {
    ArgumentOfARecursiveFieldInNoUniverse = "argument-of-a-recursive-field-in-no-universe" {
    BaseOfASubtype = "base-of-a-subtype" { base_is: BinderSort },
    BinderSortAsATerm = "binder-sort-as-a-term" { written: BinderSort },
    BOfAVTypeInNoUniverse = "b-of-a-v-type-in-no-universe" {
    CodomainOfAFunctionType = "codomain-of-a-function-type" { codomain_is: BinderSort },
    CofibrationAsATerm = "cofibration-as-a-term",
    ComponentInNoUniverse = "component-in-no-universe" {
    FamilyOfAnExtensionTypeInNoUniverse = "family-of-an-extension-type-in-no-universe" {
    FieldOfAConstructorInNoUniverse = "field-of-a-constructor-in-no-universe" {
    FieldOfARecordInNoUniverse = "field-of-a-record-in-no-universe" {
    fn word(&self, to: &mut Wording) {
    if let Some(only) = only_lines {
    IndexInNoUniverse = "index-in-no-universe" {
    LetBindsABinderSort = "let-binds-a-binder-sort" {
    LineOfACoeInNoUniverse = "line-of-a-coe-in-no-universe" {
    LineOfAComInNoUniverse = "line-of-a-com-in-no-universe" {
    MatchGoalIsAPretype = "match-goal-is-a-pretype" {
    NotAType = "not-a-type" { term: ShownTerm, actual: ShownTerm, reason: Reason },
    ParameterInNoUniverse = "parameter-in-no-universe" {
    ParameterOfABlockInNoUniverse = "parameter-of-a-block-in-no-universe" {
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    SignatureIsABinderSort = "signature-is-a-binder-sort" { signature_is: BinderSort },
    TypeOfADataDeclarationEndsOtherwise = "type-of-a-data-declaration-ends-otherwise",
    TypeOfAnAxiomIsAPretype = "type-of-an-axiom-is-a-pretype" {
    TypeOfARecordDeclarationIsNoUniverse = "type-of-a-record-declaration-is-no-universe",
    UnfoldInOfNoType = "unfold-in-of-no-type" {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ExpectedType`: something stands where a type is read, and is none.
/// How the type of lines is written, if lines are all that is in the way.
/// What is found.
fn and_only_lines(to: &mut Wording, only_lines: &Option<OnlyLines>) {
impl Finding {
impl Worded for Finding {
pub enum Finding in ExpectedType {
shaped! {
use super::clauses::{BinderSort, OnlyLines};
use super::matches::{Asked, Of};
use super::reason::{Reason, Sortless};
use super::{NamedItem, Quoted, ShownTerm, Worded, Wording};
}
}
}
}
}
