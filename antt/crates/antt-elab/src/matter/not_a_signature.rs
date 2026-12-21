









                            .name(position)
                            .name(position)
                            .words(" p̄ ē) M) [ ψ ↦ j. fcoe j s (z. ")
                            .words(" p̄ ē) N | … ]`");
                        ticked(to, position);
                        ticked(to, position);
                        to.words(" has no indices, so a face's type never varies and a composite there is just `hcom r s M [ ψ ↦ j. N | … ]`");
                        to.words("'s indices it is the composition of coerced terms, `hcom r s (fcoe r s (z. ")
                        to.words("at a position of fixed index it is just `hcom r s M [ ψ ↦ j. N | … ]`; along a line in ");
                    "`coe` is not among the forms of a face (antt's docs/kernel/hits.md \"Faces\")",
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .clause(declared)
                    .clause(declared)
                    .clause(declared)
                    .clause(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared)
                    .name(declared_under)
                    .name(declared_under)
                    .name(ends_in)
                    .name(ends_in)
                    .name(head)
                    .name(sort)
                    .number(*arguments as u64)
                    .number(*indices as u64)
                    .number(*nth_field as u64)
                    .quoted(written)
                    .words(" applied to its fields (and its dimensions, if it has any), `λ` over an external argument around such a term, an `hcom r s … [ ψ ↦ j. … | … ]` whose cap and tubes are such terms, or — between indices — `fcoe r s (z. X p̄ ē) …` around one; not an arbitrary term");
                    .words(" applied to their fields and dimensions, `λ` over an external argument, and `hcom r s … [ψ ↦ j. … | …]` of such terms (between indices, `fcoe r s (z. X p̄ ē) …`). A face cannot go through a definition; if ");
                    .words(" argument(s) — `λ ȳ. hcom … (f ȳ) [ … ]` — since its type is the field's instance at those arguments");
                    .words(" goes under a λ binding all its ")
                    .words(" index term(s); an implicit parameter or index is left out, or given by its name in its place");
                    .words(" itself at the declaration's own parameters and some indices, `(z. X p̄ ē)` — a face is carried between indices of the family being declared, never along another type (antt's docs/kernel/hits.md \"Faces\")");
                    .words(" may occur in a constructor's type only at the end of a field's type, as `X …` or `B → X …` with `X` the type, and `")
                    .words(" p̄ ē [ i = 0 ↦ x | i = 1 ↦ y ]`");
                    .words(" p̄ ē) x y`, or the extension type `(i : 𝕀) → ")
                    .words(" … [ i = 0 ↦ x | i = 1 ↦ y ]`; or, if the constructor was meant to make ");
                    .words(" … [ … ]`");
                    .words(" … [ … ]`)");
                    .words(" …) x y` / `(i : 𝕀) → ")
                    .words(" …) x y`, or `(i : 𝕀) → ")
                    .words(" …) → x ≡ y`; to make it a set, use a hub and spokes: antt's docs/primer-cubes.md, \"Set truncation and set quotients\"");
                    .words(" …` (a sibling sort may be the target of its recursive FIELDS)");
                    .words(" …` (or, for a path constructor, `x ≡ y` / `Path (")
                    .words(" …` last, as in `c : A → ")
                    .words(" …` nor a path-type definition — one over exactly a family `(A : Type ℓ)` and two endpoints `(x y : A)`, or one point `(x : A)` for both ends, with at most one level parameter, that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]`, as `◌≡◌` and `Path` are (`x ≡ y`, `Path A x y`; a family COMPUTED from the arguments, as `PathP (λ _. ")
                    .words(" …` or a path type `x ≡ y` / `Path A x y`");
                    .words(" …` takes no level arguments: inside its declaration ");
                    .words(" …`");
                    .words(" …`, `Path (")
                    .words(" …`, a sibling sort of the `mutual` block: a constructor constructs the sort it is declared under")
                    .words(" …`, and this one is a path in something else")
                    .words(" …`, and this one's does not")
                    .words(" …`; a constructor of ");
                    .words(") x y`, a head with further parameters, or one whose family sits at a compound universe `Type (ℓ + 1)` is not recognized)")
                    .words(": a face may use only THIS declaration's earlier constructors (applied to their fields and dimensions) and the constructor's own recursive fields");
                    .words("` but its type ends in `")
                    .words("` is not of that form");
                    .words("`, or make its target `")
                    .words("`, so it must be a path in `")
                    .words("`, so its type must end in `")
                    .words("end it in the target `")
                    .words("move it under `data ")
                    .words("put what the constructor takes first and `")
                    .words("write `x ≡ y` with `x`, `y` in `")
                    .words("write the boundary term itself, or an `hcom` of boundary terms");
                    .words("write the extension type `(i : 𝕀) → ")
                    .words("write the face, or leave the constructor out until it is known");
                    .words("write the family, `Path (")
                    .words(WRITE_FCOE);
                    0 => {
                    _ => {
                    ticked(to, &closed_by.constructor);
                    ticked(to, &closed_by.named_by);
                    ticked(to, data);
                    to.words(" naming ");
                    to.words(" through ").list(through, ", ", ticked);
                    to.words(" — inside this block ");
                    to.words("'s constructor, whatever else bears the name");
                    to.words(", ");
                    to.words("`").name(item).words("`");
                    }
                    }
                )
                ..
                ..
                ..
                .advice()
                .words(WRITE_FCOE);
                arguments,
                closed_by,
                constructor,
                constructor,
                data,
                declared,
                declared,
                declared,
                declared_under,
                definition,
                definition,
                ends_in,
                function,
                if !through.is_empty() {
                if let Some(closed_by) = closed_by {
                let ticked = |to: &mut Wording, item: &NamedItem| {
                match indices {
                nth_field,
                through,
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, data);
                ticked(to, data);
                ticked(to, declared);
                ticked(to, declared);
                ticked(to, declared);
                ticked(to, definition);
                ticked(to, definition);
                ticked(to, definition);
                ticked(to, function);
                ticked(to, function);
                ticked(to, operator);
                ticked(to, position);
                ticked(to, position);
                ticked(to, sort);
                ticked(to, sort);
                to.clause(declared)
                to.words(
                to.words(" a proposition, write `(x y : ")
                to.words(" applied to its parameters exactly as declared and then to ")
                to.words(" has no indices; within one type a face needs no coercion")
                to.words(" is a constructor of another data type, not of ")
                to.words(" is a definition, and a face of a constructor's boundary is not an arbitrary term: it is a term of the closed boundary grammar (antt's docs/kernel/hits.md \"Faces\") — this constructor's recursive fields, EARLIER constructors of ")
                to.words(" is always at the declaration's own levels, so write it applied to its parameters and indices only");
                to.words(" is an indexed family, so the target's indices are written nowhere")
                to.words(" leads back to ");
                to.words(" mentions ");
                to.words(" must end in its target `")
                to.words(" stands for a composite of paths here, write that composite out: a reversed path `sym p` at dimension i is `hcom 0 1 (p 0) [ i = 0 ↦ j. p j | i = 1 ↦ j. p 0 ]`, a concatenation `p ∙ q` at i is `hcom 0 1 (p i) [ i = 0 ↦ j. p 0 | i = 1 ↦ j. q j ]` (with `p 0` itself written as a boundary term — the earlier constructor it is a face of, or `p 0` when `p` is an earlier path constructor)");
                to.words("'s infinitary field ")
                to.words(", a function of the same `mutual` block, and ");
                to.words(", which is a function, not a type")
                to.words(", which is neither the target `")
                to.words(": a data type and a function each defined through the other — induction-recursion — which the kernel's theory of signatures does not admit (antt's docs/kernel/signatures.md R5)");
                to.words(": it moves a boundary term between that sort's indices");
                to.words("`tcoe` is not among the forms of a face (antt's docs/kernel/hits.md \"Faces\"): a face stays at the declaration's own parameters")
                to.words("a `com` in a face is written through the grammar's own forms (antt's docs/kernel/hits.md \"Faces\"): ");
                to.words("a coercion in a face carries a boundary term between INDICES of the position's sort (`fcoe r s (z. X p̄ ē) m`), and ");
                to.words("a constructor with dimensions ends in its boundary system over them: `… (i : 𝕀) → X … [ i = 0 ↦ … | i = 1 ↦ … ]` — any faces over its own dimensions, `[ ]` for none (a constructor's target is never the bare line `(i : 𝕀) → X`)");
                to.words("a constructor's (or recursive field's) target must be ");
                to.words("a constructor's boundary system follows its target directly, `… (i : 𝕀) → X … [ … ]`: parenthesized, `(X … [ … ])` is the cubical subtype (a pretype), not a constructor's target and boundary");
                to.words("a constructor's dimension `(i : 𝕀)` comes after ALL its fields");
                to.words("a constructor's dimension is a NAMED binder, `(i : 𝕀) →`, followed by the target and its boundary system `X … [ … ]`");
                to.words("a constructor's dimension is an explicit binder `(i : 𝕀)`");
                to.words("a constructor's dimensions go in ONE telescope before its boundary: `… (i j : 𝕀) → X … [ … ]`, not `(i : 𝕀) → (j : 𝕀) → …`");
                to.words("a face of a path constructor's boundary is a term of the closed boundary grammar (antt's docs/kernel/hits.md \"Faces\"): a recursive field of the constructor (possibly applied), an earlier constructor of ")
                to.words("a hole cannot stand for a face of a constructor's boundary (the boundary is part of the type's definition, checked when the declaration is installed)")
                to.words("a recursive field's argument binders are explicit `(y : B)`");
                to.words("a λ is read in a face only at an INFINITARY recursive position of an earlier constructor (a field `(ȳ : B̄) → X ē`), binding at most that field's arguments; a face itself, or an ordinary recursive position, takes no λ");
                to.words("in a face, a composition or coercion stands by itself — it is not applied to arguments");
                to.words("in this face, a composition at ");
                to.words("the data declaration ");
                to.words("the line of an `fcoe` in a face must be ")
                to.words("the line of an `fcoe` in a face stays within the sort of the position it stands at, ");
                to.words("the parameters of a constructor's target must be the declaration's parameter variables, in order (uniform parameters); what varies between constructors is an INDEX, declared after the colon");
                to.words("the target `")
                to.words("this constructor is declared under `data ")
                to.words("this constructor is declared under `data ")
                to.words("this constructor's type ends in `")
                to.words("this constructor's type ends in an application of ");
                to.words("this constructor's type ends in an operator section of ");
                to.words("this is a recursive field of the constructor being declared: in its boundary it may stand only as a face itself or at a recursive position of an earlier constructor — not inside an external argument (antt's docs/kernel/signatures.md R2, the closed boundary grammar)");
                to.words("this path constructor is declared under `data ")
                to.words("this path constructor's type leaves its family implicit, but ");
                }
                }
                }
                };
            Finding::BinderOfARecursiveFieldNotExplicit { .. } => {
            Finding::BoundaryInParentheses { .. } => {
            Finding::CoeAlongAnotherType { declared, .. } => {
            Finding::CoeInAFace => {
            Finding::CoeLeavesItsSort { position, .. } => {
            Finding::CoeWithoutIndices { position } => {
            Finding::ComInAFace { position, indices } => {
            Finding::CompositionAppliedInAFace { .. } => {
            Finding::CompositionShortOfTheArgumentsOfAField {
            Finding::ConstructorOfAnotherTypeInAFace {
            Finding::DefinitionInAFace {
            Finding::DimensionNotExplicit { .. } => {
            Finding::DimensionNotNamed { .. } => {
            Finding::DimensionsInSeveralTelescopes { .. } => {
            Finding::DimensionsWithoutABoundary { .. } => {
            Finding::DoesNotEndInItsType { declared, .. } => {
            Finding::EndsInADefinition {
            Finding::EndsInAnotherItem { head, declared, .. } => {
            Finding::EndsInASection { operator, declared } => {
            Finding::EndsInASibling {
            Finding::FamilyLeftImplicit { declared, .. } => {
            Finding::FieldAfterADimension { .. } => {
            Finding::HoleInAFace => {
            Finding::InductionRecursion {
            Finding::LambdaInAFace => {
            Finding::NotAFieldsForm { declared, written } => {
            Finding::NotInTheGrammarOfFaces { declared } => {
            Finding::ParameterOfATargetNotUniform { .. } => {
            Finding::PathInAnotherType { declared, .. } => {
            Finding::RecursiveFieldInAnExternalArgument => {
            Finding::TargetNotAsDeclared { sort, indices, .. } => {
            Finding::TargetTakesNoLevels { sort } => {
            Finding::TcoeInAFace => {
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
        /// as the author wrote it; `whole()` where the name has one candidate
        /// how many arguments stand there
        /// how many arguments the field has
        /// how many explicit indices the sort has
        /// how many indices it has
        /// how many indices that type has
        /// how many of them the λs bind
        /// it is an `fcoe`; else an `hcom`
        /// its type is `𝕀`; else it is a field that follows a dimension
        /// one of them is given by a name
        /// the constructors that the name may mean, each by the kernel's name, which does not say its type
        /// the dimensions before it, those that have names
        /// the first dimension that stands too early, by its name; none: it has no name
        /// the function that it mentions, at the error's place
        /// The last on that way mentions the declaration by a constructor of it, and not by its own name.
        /// the members of the block on the shortest way from the function back to the declaration, between the two
        /// the type of the position that it stands at
        /// the type of the position that the `fcoe` stands at
        /// the type that the constructor is declared under
        /// the type that the constructor is declared under
        /// the type that the constructor is declared under
        /// those of the first telescope that have names
        /// those that have names
        /// those that stand before the boundary
        /// what it ends in holds a type being declared, under another head
        /// what it is a path in holds a type being declared, under another head
        /// which of the constructor's fields, from 1
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        /// which of the declaration's parameters, from 1, those of the enclosing `mod _` blocks counted
        arguments: usize,
        arguments: usize,
        binder: Option<NamedItem>,
        binder: Option<NamedItem>,
        bound: usize,
        candidates: Vec<NamedItem>,
        closed_by: Option<Box<ClosedByAConstructor>>,
        coercion: bool,
        constructor: NamedItem,
        constructor: NamedItem,
        data: Box<NamedItem>,
        declared: Declared,
        declared: Declared,
        declared: NamedItem,
        declared: NamedItem,
        declared: NamedItem,
        declared: NamedItem,
        declared: NamedItem,
        declared: NamedItem,
        definition: NamedItem,
        dimension: Option<NamedItem>,
        dimension_at: crate::span::Span,
        dimensions: Vec<NamedItem>,
        dimensions: Vec<NamedItem>,
        fault: TargetsFault,
        function: Box<NamedItem>,
        given: usize,
        head: NamedItem,
        head_is: Item,
        indices: usize,
        indices: usize,
        indices: usize,
        inner: Vec<NamedItem>,
        is_a_dimension: bool,
        match self {
        mentions_a_declared_type: bool,
        mentions_a_declared_type: bool,
        named: bool,
        nth: usize,
        nth: usize,
        nth_field: usize,
        operator: NamedItem,
        outer: Vec<NamedItem>,
        position: NamedItem,
        position: NamedItem,
        sort: NamedItem,
        through: Vec<NamedItem>,
        why: NoPathType,
        written: NotExplicit,
        written: NotExplicit,
        }
    /// A `coe` stands in a face at a position whose type has indices.
    /// A `coe`, an `fcoe` or a `tcoe` stands in a face at a position whose type has no indices.
    /// A `com` stands in a face.
    /// A `data` declaration of a `mutual` block mentions a function of the block, and that function leads back to the declaration through what it mentions. The error's place is the mention.
    /// a `ruleset`
    /// A `tcoe` stands in a face at a position whose type has indices.
    /// A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit.
    /// a constructor
    /// A constructor's dimension has no name: `𝕀 → …`. The error's place is what follows it.
    /// A constructor's dimensions stand in two telescopes: `(i : 𝕀) → (j : 𝕀) → X … [ … ]`.
    /// A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are.
    /// A constructor's type ends in a section of an operator, `(x ≡◌)`.
    /// A constructor's type ends in an item applied that antt does not take for a definition.
    /// A constructor's type ends in another type of the `mutual` block than the one that it is declared under.
    /// a data type
    /// a declared record
    /// a definition of a cached module that is not loaded yet. (The run that meets one counts for nothing, and is made again with the module loaded: no caller is known to see this.)
    /// A face is headed by a constructor of an admitted data type.
    /// A face is headed by a definition.
    /// A face is none of the forms of the grammar of faces, and none of those that have a finding of their own.
    /// A field's type ends in `written`, which holds a type being declared and is headed by nothing that a type can be headed by: `node : (T , T) → T`.
    /// A hole stands for a face.
    /// A parameter of a target `X p̄ ē` is written as something other than the declaration's own variable at that position.
    /// A path constructor is a path in something other than the type that it is declared under.
    /// A path constructor is written `x ≡ y`, with its family left implicit, and the type that it is declared under has indices.
    /// A point constructor's type does not end in the type that it is declared under.
    /// a tactic
    /// A target `X p̄ ē` is given level arguments. The error's place is the application to them.
    /// A target `X p̄ ē`, at the end of a constructor's type or of a recursive field's, or in the line of an `fcoe` in a face, has other arguments than the declaration gives `X`.
    /// A λ stands in a face where no infinitary field of an earlier constructor is.
    /// After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the boundary stand bare.
    /// After a constructor's dimensions stands no boundary: `(i : 𝕀) → X`.
    /// An `hcom` or an `fcoe` in a face is applied to arguments.
    /// an endpoint is not declared in the family, `(x : A)`
    /// An explicit parameter is not written in its turn: nothing is left, or an argument given by a name stands there.
    /// In a constructor's boundary a recursive field of the constructor stands inside an external argument.
    /// In a constructor's type a binder at or after the first dimension is not explicit.
    /// In a constructor's type a dimension is followed by a field, `(i : 𝕀) (x : A) → …`, or by anything else in an arrow of its own, `(i : 𝕀) → A → …`, `(i : 𝕀) → (j : 𝕀) → X`. The error's
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than the field has arguments.
    /// it has not come to a head after the 256 steps that antt takes here
    /// it unfolds to an application that computes no further
    /// it unfolds to something other than an extension type
    /// it, or a definition that it unfolds to, has no body to read: an axiom, say, or a declaration with holes that stands by its signature
    /// it, or a definition that it unfolds to, is sealed: antt looks through no sealed definition here, whatever stands behind it
    /// place is what follows.
    /// the definition takes an argument that is neither the family nor an endpoint
    /// the extension type has several dimensions
    /// the extension type's faces are not `i = 0` and `i = 1`, one of each
    /// the family is not declared as `(A : Type ℓ)`
    /// the family's universe is compound, `Type (ℓ + 1)`, or the definition has a level parameter of its own beside the family's
    /// The line of an `fcoe` in a face is headed by something other than a type being declared.
    /// The line of an `fcoe` in a face lies in another type of the `mutual` block than the position that the `fcoe` stands at.
    /// the line of the extension type is not one of the definition's arguments by itself: it is computed
    /// the member of the block that names the constructor: the last on the way, or the function itself
    /// the projection function of a record's field
    /// What stands after the parameters is not one plain term for each explicit index, with implicit ones by name among them.
    /// what stands on a face is not one of the definition's arguments by itself
    BinderOfARecursiveFieldNotExplicit = "binder-of-a-recursive-field-not-explicit" {
    BoundaryInParentheses = "boundary-in-parentheses" {
    CoeAlongAnotherType = "coe-in-a-face-along-another-type" {
    CoeInAFace = "coe-in-a-face",
    CoeLeavesItsSort = "coe-in-a-face-leaves-its-sort" { position: NamedItem, line_in: NamedItem },
    CoeWithoutIndices = "coe-in-a-face-without-indices" { position: NamedItem },
    ComInAFace = "com-in-a-face" {
    CompositionAppliedInAFace = "composition-applied-in-a-face" {
    CompositionShortOfTheArgumentsOfAField = "composition-short-of-the-arguments-of-a-field" {
    Constructor,
    ConstructorOfAnotherTypeInAFace = "constructor-of-another-type-in-a-face" {
    DataType,
    DefinitionInAFace = "definition-in-a-face" { definition: NamedItem, declared: Declared },
    DimensionNotExplicit = "dimension-not-explicit" {
    DimensionNotNamed = "dimension-not-named" { dimension_at: crate::span::Span },
    DimensionsInSeveralTelescopes = "dimensions-in-several-telescopes" {
    DimensionsWithoutABoundary = "dimensions-without-a-boundary" {
    DoesNotEndInItsType = "constructor-does-not-end-in-its-type" {
    EndpointComputed,
    EndpointNotInTheFamily,
    EndsInADefinition = "constructor-ends-in-a-definition" {
    EndsInAnotherItem = "constructor-ends-in-another-item" {
    EndsInASection = "constructor-ends-in-a-section" {
    EndsInASibling = "constructor-ends-in-a-sibling" { declared_under: NamedItem, ends_in: NamedItem },
    FamilyComputed,
    FamilyLeftImplicit = "family-of-a-path-constructor-left-implicit" {
    FamilyNotAType,
    FieldAfterADimension = "field-after-a-dimension" {
    fn word(&self, to: &mut Wording) {
    FurtherArguments,
    HoleInAFace = "hole-in-a-face",
    Indices {
    InductionRecursion = "induction-recursion" {
    LambdaInAFace = "lambda-in-a-face",
    NotAFieldsForm = "field-not-of-the-form" { declared: Declared, written: Quoted },
    NotAnExtensionType,
    NotInTheGrammarOfFaces = "not-in-the-grammar-of-faces" { declared: Declared },
    NotLoaded,
    NotRead,
    NotTheTwoEndpoints,
    OtherLevels,
    Parameter {
    ParameterOfATargetNotUniform = "parameter-of-a-target-not-uniform" {
    PathInAnotherType = "path-constructor-in-another-type" {
    Projection,
    pub constructor: NamedItem,
    pub named_by: NamedItem,
    Record,
    RecursiveFieldInAnExternalArgument = "recursive-field-in-an-external-argument",
    Ruleset,
    Sealed,
    SeveralDimensions,
    StuckApplication,
    Tactic,
    TargetNotAsDeclared = "target-not-as-declared" {
    TargetTakesNoLevels = "target-takes-no-levels" { sort: NamedItem },
    TcoeInAFace = "tcoe-in-a-face",
    to.words("`").name(item).words("`");
    TooManySteps,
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
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NotASignature`: a `data` declaration is not in the grammar of signatures (docs/kernel/signatures.md), or a face of a constructor's boundary is not in the closed grammar of
//! faces (docs/kernel/hits.md, "Faces").
/// How the way back to a `data` declaration closes, where it is not by the declaration's own name.
/// In what a target's arguments differ from the declaration.
/// that antt finds in the way (`Elab::path_shape`).
/// What an item is that antt does not take for a definition.
/// What is found.
/// Why a definition is no path-type definition, one that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exactly its family `A` and its endpoints `x` and `y`: the first thing
const WRITE_FCOE: &str = "to carry a boundary term between indices of the family being declared, write `fcoe r s (z. X p̄ ē) m`";
fn ticked(to: &mut Wording, item: &NamedItem) {
impl Worded for Finding {
pub enum Finding in NotASignature {
pub enum Item {
pub enum NoPathType {
pub enum TargetsFault {
pub struct ClosedByAConstructor {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
use super::clauses::NotExplicit;
use super::nested_recursion::Declared;
use super::{NamedItem, Quoted, Worded, Wording};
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
