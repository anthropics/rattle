// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NotASignature`: a `data` declaration is not in the grammar of signatures (docs/kernel/signatures.md), or a face of a constructor's boundary is not in the closed grammar of
//! faces (docs/kernel/hits.md, "Faces").

use super::clauses::NotExplicit;
use super::nested_recursion::Declared;
use super::{NamedItem, Quoted, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NotASignature {
    /// A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit.
    BinderOfARecursiveFieldNotExplicit = "binder-of-a-recursive-field-not-explicit" {
        binder: Option<NamedItem>,
        written: NotExplicit,
    },
    /// After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the boundary stand bare.
    BoundaryInParentheses = "boundary-in-parentheses" {
        /// the dimensions before it, those that have names
        dimensions: Vec<NamedItem>,
    },
    /// A `coe` stands in a face at a position whose type has indices.
    CoeInAFace = "coe-in-a-face",
    /// The line of an `fcoe` in a face is headed by something other than a type being declared.
    CoeAlongAnotherType = "coe-in-a-face-along-another-type" {
        declared: Declared,
        /// the type of the position that the `fcoe` stands at
        position: NamedItem,
    },
    /// The line of an `fcoe` in a face lies in another type of the `mutual` block than the position that the `fcoe` stands at.
    CoeLeavesItsSort = "coe-in-a-face-leaves-its-sort" { position: NamedItem, line_in: NamedItem },
    /// A `coe`, an `fcoe` or a `tcoe` stands in a face at a position whose type has no indices.
    CoeWithoutIndices = "coe-in-a-face-without-indices" { position: NamedItem },
    /// A `com` stands in a face.
    ComInAFace = "com-in-a-face" {
        /// the type of the position that it stands at
        position: NamedItem,
        /// how many indices that type has
        indices: usize,
    },
    /// An `hcom` or an `fcoe` in a face is applied to arguments.
    CompositionAppliedInAFace = "composition-applied-in-a-face" {
        /// it is an `fcoe`; else an `hcom`
        coercion: bool,
        arguments: usize,
    },
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than the field has arguments.
    CompositionShortOfTheArgumentsOfAField = "composition-short-of-the-arguments-of-a-field" {
        constructor: NamedItem,
        /// which of the constructor's fields, from 1
        nth_field: usize,
        /// how many arguments the field has
        arguments: usize,
        /// how many of them the λs bind
        bound: usize,
    },
    /// A point constructor's type does not end in the type that it is declared under.
    DoesNotEndInItsType = "constructor-does-not-end-in-its-type" {
        declared: NamedItem,
        /// what it ends in holds a type being declared, under another head
        mentions_a_declared_type: bool,
    },
    /// A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are.
    EndsInADefinition = "constructor-ends-in-a-definition" {
        definition: NamedItem,
        /// the type that the constructor is declared under
        declared: NamedItem,
        why: NoPathType,
    },
    /// A constructor's type ends in a section of an operator, `(x ≡◌)`.
    EndsInASection = "constructor-ends-in-a-section" {
        operator: NamedItem,
        /// the type that the constructor is declared under
        declared: NamedItem,
    },
    /// A constructor's type ends in another type of the `mutual` block than the one that it is declared under.
    EndsInASibling = "constructor-ends-in-a-sibling" { declared_under: NamedItem, ends_in: NamedItem },
    /// A constructor's type ends in an item applied that antt does not take for a definition.
    EndsInAnotherItem = "constructor-ends-in-another-item" {
        head: NamedItem,
        head_is: Item,
        /// the type that the constructor is declared under
        declared: NamedItem,
    },
    /// A face is headed by a constructor of an admitted data type.
    ConstructorOfAnotherTypeInAFace = "constructor-of-another-type-in-a-face" {
        /// as the author wrote it; `whole()` where the name has one candidate
        constructor: NamedItem,
        /// the constructors that the name may mean, each by the kernel's name, which does not say its type
        candidates: Vec<NamedItem>,
        declared: Declared,
    },
    /// A face is headed by a definition.
    DefinitionInAFace = "definition-in-a-face" { definition: NamedItem, declared: Declared },
    /// In a constructor's type a binder at or after the first dimension is not explicit.
    DimensionNotExplicit = "dimension-not-explicit" {
        binder: Option<NamedItem>,
        written: NotExplicit,
        /// its type is `𝕀`; else it is a field that follows a dimension
        is_a_dimension: bool,
    },
    /// A constructor's dimension has no name: `𝕀 → …`. The error's place is what follows it.
    DimensionNotNamed = "dimension-not-named" { dimension_at: crate::span::Span },
    /// A constructor's dimensions stand in two telescopes: `(i : 𝕀) → (j : 𝕀) → X … [ … ]`.
    DimensionsInSeveralTelescopes = "dimensions-in-several-telescopes" {
        /// those of the first telescope that have names
        outer: Vec<NamedItem>,
        /// those that stand before the boundary
        inner: Vec<NamedItem>,
    },
    /// After a constructor's dimensions stands no boundary: `(i : 𝕀) → X`.
    DimensionsWithoutABoundary = "dimensions-without-a-boundary" {
        /// those that have names
        dimensions: Vec<NamedItem>,
    },
    /// A path constructor is written `x ≡ y`, with its family left implicit, and the type that it is declared under has indices.
    FamilyLeftImplicit = "family-of-a-path-constructor-left-implicit" {
        declared: NamedItem,
        /// how many indices it has
        indices: usize,
    },
    /// In a constructor's type a dimension is followed by a field, `(i : 𝕀) (x : A) → …`, or by anything else in an arrow of its own, `(i : 𝕀) → A → …`, `(i : 𝕀) → (j : 𝕀) → X`. The error's
    /// place is what follows.
    FieldAfterADimension = "field-after-a-dimension" {
        /// the first dimension that stands too early, by its name; none: it has no name
        dimension: Option<NamedItem>,
        dimension_at: crate::span::Span,
    },
    /// A field's type ends in `written`, which holds a type being declared and is headed by nothing that a type can be headed by: `node : (T , T) → T`.
    NotAFieldsForm = "field-not-of-the-form" { declared: Declared, written: Quoted },
    /// A hole stands for a face.
    HoleInAFace = "hole-in-a-face",
    /// A `data` declaration of a `mutual` block mentions a function of the block, and that function leads back to the declaration through what it mentions. The error's place is the mention.
    InductionRecursion = "induction-recursion" {
        data: Box<NamedItem>,
        /// the function that it mentions, at the error's place
        function: Box<NamedItem>,
        /// the members of the block on the shortest way from the function back to the declaration, between the two
        through: Vec<NamedItem>,
        /// The last on that way mentions the declaration by a constructor of it, and not by its own name.
        closed_by: Option<Box<ClosedByAConstructor>>,
    },
    /// A λ stands in a face where no infinitary field of an earlier constructor is.
    LambdaInAFace = "lambda-in-a-face",
    /// A face is none of the forms of the grammar of faces, and none of those that have a finding of their own.
    NotInTheGrammarOfFaces = "not-in-the-grammar-of-faces" { declared: Declared },
    /// A parameter of a target `X p̄ ē` is written as something other than the declaration's own variable at that position.
    ParameterOfATargetNotUniform = "parameter-of-a-target-not-uniform" {
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
    },
    /// A path constructor is a path in something other than the type that it is declared under.
    PathInAnotherType = "path-constructor-in-another-type" {
        declared: NamedItem,
        /// what it is a path in holds a type being declared, under another head
        mentions_a_declared_type: bool,
    },
    /// In a constructor's boundary a recursive field of the constructor stands inside an external argument.
    RecursiveFieldInAnExternalArgument = "recursive-field-in-an-external-argument",
    /// A target `X p̄ ē`, at the end of a constructor's type or of a recursive field's, or in the line of an `fcoe` in a face, has other arguments than the declaration gives `X`.
    TargetNotAsDeclared = "target-not-as-declared" {
        sort: NamedItem,
        /// how many explicit indices the sort has
        indices: usize,
        fault: TargetsFault,
    },
    /// A target `X p̄ ē` is given level arguments. The error's place is the application to them.
    TargetTakesNoLevels = "target-takes-no-levels" { sort: NamedItem },
    /// A `tcoe` stands in a face at a position whose type has indices.
    TcoeInAFace = "tcoe-in-a-face",
}
}

shaped! {
/// How the way back to a `data` declaration closes, where it is not by the declaration's own name.
pub struct ClosedByAConstructor {
    /// the member of the block that names the constructor: the last on the way, or the function itself
    pub named_by: NamedItem,
    pub constructor: NamedItem,
}
}

shaped! {
/// What an item is that antt does not take for a definition.
pub enum Item {
    /// a data type
    DataType,
    /// a constructor
    Constructor,
    /// a declared record
    Record,
    /// the projection function of a record's field
    Projection,
    /// a `ruleset`
    Ruleset,
    /// a tactic
    Tactic,
    /// a definition of a cached module that is not loaded yet. (The run that meets one counts for nothing, and is made again with the module loaded: no caller is known to see this.)
    NotLoaded,
}
}

shaped! {
/// Why a definition is no path-type definition, one that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exactly its family `A` and its endpoints `x` and `y`: the first thing
/// that antt finds in the way (`Elab::path_shape`).
pub enum NoPathType {
    /// it, or a definition that it unfolds to, is sealed: antt looks through no sealed definition here, whatever stands behind it
    Sealed,
    /// it, or a definition that it unfolds to, has no body to read: an axiom, say, or a declaration with holes that stands by its signature
    NotRead,
    /// it has not come to a head after the 256 steps that antt takes here
    TooManySteps,
    /// it unfolds to an application that computes no further
    StuckApplication,
    /// it unfolds to something other than an extension type
    NotAnExtensionType,
    /// the extension type has several dimensions
    SeveralDimensions,
    /// the extension type's faces are not `i = 0` and `i = 1`, one of each
    NotTheTwoEndpoints,
    /// the line of the extension type is not one of the definition's arguments by itself: it is computed
    FamilyComputed,
    /// what stands on a face is not one of the definition's arguments by itself
    EndpointComputed,
    /// the definition takes an argument that is neither the family nor an endpoint
    FurtherArguments,
    /// an endpoint is not declared in the family, `(x : A)`
    EndpointNotInTheFamily,
    /// the family is not declared as `(A : Type ℓ)`
    FamilyNotAType,
    /// the family's universe is compound, `Type (ℓ + 1)`, or the definition has a level parameter of its own beside the family's
    OtherLevels,
}
}

shaped! {
/// In what a target's arguments differ from the declaration.
pub enum TargetsFault {
    /// An explicit parameter is not written in its turn: nothing is left, or an argument given by a name stands there.
    Parameter {
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
    },
    /// What stands after the parameters is not one plain term for each explicit index, with implicit ones by name among them.
    Indices {
        /// how many arguments stand there
        given: usize,
        /// one of them is given by a name
        named: bool,
    },
}
}

fn ticked(to: &mut Wording, item: &NamedItem) {
    to.words("`").name(item).words("`");
}

const WRITE_FCOE: &str = "to carry a boundary term between indices of the family being declared, write `fcoe r s (z. X p̄ ē) m`";

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BinderOfARecursiveFieldNotExplicit { .. } => {
                to.words("a recursive field's argument binders are explicit `(y : B)`");
            }
            Finding::BoundaryInParentheses { .. } => {
                to.words("a constructor's boundary system follows its target directly, `… (i : 𝕀) → X … [ … ]`: parenthesized, `(X … [ … ])` is the cubical subtype (a pretype), not a constructor's target and boundary");
            }
            Finding::CoeInAFace => {
