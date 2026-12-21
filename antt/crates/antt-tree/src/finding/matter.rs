// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every finding by its kind, with its code and what the wording needs of it. `docs/elaborator/codes/` has the codes, with the fields
//! that a report shows: those are worked out from these, the text and the rows.

use super::parts::*;
use super::{
    Blank, Finding, KernelKind, Kind, Limit, Meets, Meta, Place, Said, Shown, ShownLevel, Stopped,
    Thing, Why,
};

super::matters! {
    BoundaryMismatch {
        /// A comparison that a boundary rests on had to wait for a blank, and failed once that was solved.
        BoundaryConditionFailedAfterWaiting = "boundary-condition-failed-after-waiting" { pair: Box<PairThatWaited>, reason: Why },
        /// In a pair that is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`, the cap is not a side coerced back along the
        /// type's tube.
        CapOfAPairAtACompositeType = "cap-of-a-pair-at-a-composite-type" { face: Shown, ty: Shown, want: Shown, got: Shown, reason: Why },
        /// What is checked against an extension (path) type differs, on a face, from what the type requires there.
        /// `ty`, `got`, `want`: on the face, under the cube's dimensions and no further binder. `unwritten`: how many of the innermost
        /// binders there no text writes.
        DiffersFromTheBoundaryOfItsExtensionType = "differs-from-the-boundary-of-its-extension-type" { unwritten: u32, face: Shown, what: Meets, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        /// A term that is checked into a cubical subtype, `A [φ ↦ u]`, differs from `u` on a face.
        DiffersFromTheFacesOfItsSubtype = "differs-from-the-faces-of-its-subtype" { face: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        /// Two parts of one former, two tubes or two faces, differ where both hold.
        /// `face`: the branch where they differ; `earlier`: the earlier part's branch; both as formulas of the context outside the faces.
        /// `ty`: none for two types.
        PartsDisagree = "parts-disagree" { former: Former, face: Shown, earlier: Shown, ty: Option<Shown>, got: Shown, want: Shown, reason: Why, waited: bool },
        /// The second component of a `vin` is not its type's equivalence applied to the first.
        SecondComponentOfAVin = "second-component-of-a-vin" { face: Shown, ty: Shown, want: Shown, got: Shown, reason: Why },
        /// In a pair that is checked against a composite type, two sides differ where both their faces hold.
        SidesOfAPairAtACompositeTypeDisagree = "sides-of-a-pair-at-a-composite-type-disagree" { face: Shown, earlier: Shown, ty: Shown, got: Shown, want: Shown, reason: Why },
        /// A text at `[φ ∨ ψ] → A`, which is elaborated once under each alternative, comes out differently under two of them where both
        /// hold.
        TextDiffersBetweenAlternatives = "text-differs-between-alternatives" { face: Shown, earlier: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        /// A tube of a composition does not start at the cap.
        /// `start`: the dimension `r`; all is shown outside the tube's binder.
        TubeDoesNotStartAtTheCap = "tube-does-not-start-at-the-cap" { former: Former, face: Shown, start: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
    }
    CannotInfer {
        /// Whether a face of a type agrees with the earlier faces where they overlap rests on a comparison that still waits when the last
        /// face has been read.
        AgreementOfFacesWaits = "agreement-of-faces-waits" { waits_for: Option<Blank> },
        /// A bare hole stands where a type is synthesized.
        BareHoleWhereNoTypeIsKnown = "bare-hole-where-no-type-is-known",
        /// `_` stands where a dimension, a cofibration or a proof is wanted.
        BlankForABinderSort = "blank-for-a-binder-sort" { wanted: BinderSort },
        /// `_` stands where a dimension is read.
        BlankForADimension = "blank-for-a-dimension",
        /// `_` stands where a type is synthesized.
        BlankWhereNoTypeIsKnown = "blank-where-no-type-is-known",
        /// A constructor that does not state its own type here is checked against a type that is not determined yet.
        ConstructorAtAnOpenType = "constructor-at-an-open-type" { expected: Shown, undetermined: Blank },
        /// A constructor that cannot state its own type stands where none is expected: several data types declare it, or its data type has
        /// parameters, levels or indices.
        /// `call`: the name with all that it is applied to.
        ConstructorNeedsItsType = "constructor-needs-its-type" { call: Place },
        /// A dimension variable stands where a term's type is synthesized.
        DimensionWhereATermIsRead = "dimension-where-a-term-is-read",
        /// `[ ]` stands where a type is read.
        EmptySystemAsAType = "empty-system-as-a-type",
        /// An implicit binder `{x}` of a λ stands where no implicit position of the signature is open: antt has bound it already, or the
        /// signature has none there.
        ImplicitBinderAnswersNothing = "implicit-binder-answers-nothing" { written: Thing },
        /// A blank stands in a written level at a place where antt infers none.
        LevelLeftBlank = "level-left-blank",
        /// An implicit binder `{y}` of a λ stands at a run of the signature's implicit positions, and names none of them, nor any further
        /// on.
        NamesNoImplicitOfTheSignature = "names-no-implicit-of-the-signature" { written: Thing, here: Vec<Thing> },
        /// A form that states no type of its own stands where none is known.
        NoTypeIsKnownHere = "no-type-is-known-here" { of: CheckedOnly },
        /// Something in the term that an `open` line of a `where` block opens is not determined by that term, which is read once, where
        /// the line stands.
        NotDeterminedByTheOpenedValue = "not-determined-by-the-opened-value" { open: Meta },
        /// Something in the body of a `where`-bound function is not determined by the `where` block itself.
        NotDeterminedByTheWhereBlock = "not-determined-by-the-where-block" { function: Thing, open: Meta },
        /// A numeral is checked against a type that is not determined yet.
        NumeralAtAnOpenType = "numeral-at-an-open-type" { expected: Shown, undetermined: Blank },
        /// A name comes by an import whose arguments a host's `let` lists, and these are too few, or their check waits.
        ArgumentsOfAnImportAreNotThere = "arguments-of-an-import-are-not-there",
        /// The value of an `open` line in a `where` block is of one record in one branch of a disjunction, and of another in another.
        OpenOfTwoRecords = "open-of-two-records",
        /// A path constructor stands short of its fields or dimensions where no type is expected, and has no function type to state.
        PathConstructorShortOfItsDimensions = "path-constructor-short-of-its-dimensions",
        /// A record's pattern binds at a type that is not determined yet.
        PatternOfARecordAtAnOpenType = "pattern-of-a-record-at-an-open-type" { undetermined: Blank },
        /// A quoted text is checked against a type that is not determined yet.
        QuotedTextAtAnOpenType = "quoted-text-at-an-open-type" { expected: Shown, undetermined: Blank },
        /// A section of a constructor stands where no type is expected, and the constructor has no function form to state one by.
        SectionOfAConstructorStatesNoType = "section-of-a-constructor-states-no-type",
        /// A constructor that several data types declare is checked against a type that is not determined yet.
        SharedConstructorAtAnOpenType = "shared-constructor-at-an-open-type" { call: Place, expected: Shown, undetermined: Blank },
        /// A tactic's name stands by itself where a term is read.
        TacticAsATerm = "tactic-as-a-term" { tactic: Thing },
        /// A call that is only ever checked stands where nothing supplies a type, and has as many arguments as the tactic's one way of
        /// being called without a word.
        TacticAtItsFullArityHasNoGoal = "tactic-at-its-full-arity-has-no-goal",
        /// A call that is only ever checked stands where nothing supplies a type; it gives an option, which ends it, and has fewer
        /// arguments than the longest way of calling the tactic without a word.
        TacticCallEndedByAnOptionHasNoGoal = "tactic-call-ended-by-an-option-has-no-goal",
        /// A call that is only ever checked stands where nothing supplies a type, and could have taken fewer of the items after it.
        TacticThatCouldTakeFewerHasNoGoal = "tactic-that-could-take-fewer-has-no-goal",
        /// A call that is only ever checked stands where nothing supplies a type, and could have taken more of the items after it, and no
        /// fewer: so it is not given too many.
        TacticThatCouldTakeMoreHasNoGoal = "tactic-that-could-take-more-has-no-goal",
        /// A call that is only ever checked stands where nothing supplies a type, and has no argument.
        TacticWithNoArgumentHasNoGoal = "tactic-with-no-argument-has-no-goal",
        /// Whether what a `tcoe` moves has the type at which the line begins is not determined yet.
        TcoeMayBeginElsewhere = "tcoe-may-begin-elsewhere" { actual: Shown, expected: Shown },
        /// The kernel is to be asked about a term in the middle of a declaration, and the term mentions something that is not determined
        /// yet.
        /// `through`: the stand-in that the term shows, if `open` is what that waits for.
        TermForTheKernelMentionsSomethingOpen = "term-for-the-kernel-mentions-something-open" { what: ForTheKernel, open: Meta, through: Option<Blank> },
        /// A tuple pattern binds at a type that is not determined yet, and something may still decide it.
        TuplePatternAtAnOpenType = "tuple-pattern-at-an-open-type" { undetermined: Blank },
        /// A check that waited has been made, and the term that it gave occurs in its own type.
        TypeDependsOnTheTermItself = "type-depends-on-the-term-itself",
        /// The type of a `where`-bound function mentions something that is not determined where the type stands.
        TypeOfAWhereFunctionMentionsSomethingOpen = "type-of-a-where-function-mentions-something-open" { function: Thing, outer: Thing, mentions: Meta },
        /// An `unfold … in` is made a constant of its own, and its type, what it mentions of its context or what follows `in` is not
        /// determined.
        UnfoldInMentionsSomethingOpen = "unfold-in-mentions-something-open" { mentions: Meta },
        /// A term stands where a type is read, and its own type is a metavariable: whether it is a type is not determined yet.
        WhetherItIsAType = "whether-it-is-a-type" { term: Shown, sort: Blank },
    }
    ConstructorArity {
        /// In a face of a constructor's boundary an earlier constructor of the declaration has another number of arguments than one for
        /// each explicit field and then one for each dimension.
        InAFace = "arguments-of-a-constructor-in-a-face" { constructor: Thing, fields: u32, dimensions: u32, given: u32 },
        /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, the λs bind more names than the field has
        /// arguments.
        InfinitaryFieldBindsTooMany = "infinitary-field-binds-too-many" { constructor: Thing, nth_field: u32, arguments: u32, bound: u32 },
    }
    ConstructorOfWrongType {
        /// A constructor is checked against something that is no data type.
        /// `expected`: the whole type, before any binder is peeled.
        AtNoDataType = "constructor-at-no-data-type" { expected: Shown },
        /// A constructor is checked against a data type that does not declare it.
        /// `call`: the whole application; `expected`: as at `AtNoDataType`.
        OfAnotherDataType = "constructor-of-another-data-type" { call: Place, expected: Shown },
    }
    DependsOnUnadmitted {
        /// A constructor is used whose data type was not admitted.
        DataTypeOfAConstructorNotAdmitted = "data-type-of-a-constructor-not-admitted" { call: Place },
        /// A derived definition of a data type that was not admitted is named.
        DerivedDefinitionsOfWhatWasNotAdmitted = "derived-definitions-of-what-was-not-admitted" { sort: Thing },
        /// A derived definition of a data type is named, and the type's derived definitions were refused when it was declared.
        DerivedDefinitionsWereRefused = "derived-definitions-were-refused" { sort: Thing },
        /// A name is used that was not admitted; or, of a section of a constructor, its data type was not.
        NotAdmitted = "not-admitted" { item: Thing },
        /// A front end's `open` names a record that was not admitted.
        OpenedRecordNotAdmitted = "opened-record-not-admitted" { record: Thing },
        /// A constructor's type ends in an application of a name that was not admitted, so that antt cannot tell whether it spells a path
        /// type.
        TypeOfAConstructorEndsInIt = "type-of-a-constructor-ends-in-what-was-not-admitted" { item: Thing },
        /// An `unfolding` line, or an `unfold … in`, names a definition that was not admitted.
        UnfoldingOfIt = "unfolding-of-what-was-not-admitted" { item: Thing },
        /// A term names a `where`-bound function that was not elaborated, for an earlier error in its block.
        WhereFunctionWasNotElaborated = "where-function-was-not-elaborated" { function: Thing },
    }
    ExpectedDataType {
        /// The type of what an `elim … as` matches on is not determined yet.
        ElimWithAMotiveOnAnOpenType = "elim-with-a-motive-on-an-open-type" { undetermined: Blank },
        /// What an `elim … as` matches on is an element of no data type.
        ElimWithAMotiveOnNoDataType = "elim-with-a-motive-on-no-data-type" { actual: Shown },
        /// The line of an `fcoe` is a data type that has no indices.
        FcoeAtADataTypeWithoutIndices = "fcoe-at-a-data-type-without-indices" { data_type: Thing },
        /// The line of a `tcoe` is not written as the data type of what the `tcoe` moves, applied to its parameters alone.
        LineOfATcoeIsAnother = "line-of-a-tcoe-is-another" { data_type: Thing, line: Shown },
        /// The line of a `tcoe` is not determined yet.
        LineOfATcoeIsOpen = "line-of-a-tcoe-is-open" { data_type: Thing, undetermined: Blank },
        /// The line of an `fcoe` is no data type.
        LineOfAnFcoeIsNoDataType = "line-of-an-fcoe-is-no-data-type" { line: Shown },
        /// The line of an `fcoe` is not determined yet.
        LineOfAnFcoeIsOpen = "line-of-an-fcoe-is-open" { undetermined: Blank },
        /// What a `tcoe` moves is an element of a data type that has no indices.
        TcoeAtADataTypeWithoutIndices = "tcoe-at-a-data-type-without-indices" { data_type: Thing },
        /// The type of what a `tcoe` moves is not determined yet.
        TcoeOfAnOpenType = "tcoe-of-an-open-type" { undetermined: Blank },
        /// What a `tcoe` moves is an element of no data type.
        TcoeOfNoDataType = "tcoe-of-no-data-type" { actual: Shown },
    }
    ExpectedFunctionType {
        /// Something is applied to an argument, and its type is not determined yet.
        AppliedAtAnOpenType = "applied-at-an-open-type" { undetermined: Blank },
        /// Something is applied to an argument, and its type is no function type and no extension type.
        /// `head`: the name that has a skeleton, else `Thing::None`; `left`: the explicit arguments from this one on.
        AppliedAtNoFunctionType = "applied-at-no-function-type" { actual: Shown, head: Thing, left: u32 },
        /// A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all.
        ClauseBindsTooFewDimensions = "clause-binds-too-few-dimensions" { writes: u32, arity: u32, expected: Shown },
        /// An element of an extension type is applied to fewer dimensions than the type has.
        CubeAppliedToTooFewDimensions = "cube-applied-to-too-few-dimensions" { given: u32, arity: u32, actual: Shown },
        /// A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no
        /// function type.
        DeclaredImplicitAtNoFunctionType = "declared-implicit-at-no-function-type" { head: Thing, implicit: Thing, actual: Shown },
        /// A dimension is applied to an argument.
        DimensionAppliedToAnArgument = "dimension-applied-to-an-argument",
        /// A λ is checked against a type that is not determined yet.
        LambdaAtAnOpenType = "lambda-at-an-open-type" { undetermined: Blank },
        /// At one of a λ's binders the type that it is checked against is no function type (at a named binder, no extension type either).
        LambdaAtNoFunctionType = "lambda-at-no-function-type" { at: AtBinder, bound_already: u32, expected: Shown },
        /// A λ, with those directly nested in its body, binds fewer dimensions than the extension type that it is checked against has.
        LambdaBindsTooFewDimensions = "lambda-binds-too-few-dimensions" { binds: u32, arity: u32, expected: Shown },
        /// A section leaves a place open where its operator's type takes no argument, or is not determined yet.
        OpenPlaceOfASectionTakesNoArgument = "open-place-of-a-section-takes-no-argument" { of: Operator, at: Shown },
        /// A section has fewer operand places left than the extension type that its operator has come to has dimensions.
        OperandsOfASectionShortOfACube = "operands-of-a-section-short-of-a-cube" { of: Operator, left: u32, arity: u32, actual: Shown },
        /// A clause has a pattern where its function's signature is no function type.
        PatternAtNoFunctionType = "pattern-at-no-function-type" { pattern: Option<Thing>, expected: Shown },
        /// A section has fewer places left open than the extension type that it is checked against has dimensions.
        SectionAtACubeOfMoreDimensions = "section-at-a-cube-of-more-dimensions" { open: u32, arity: u32, expected: Shown },
        /// A constructor's section leaves more places open than the type that it is checked against binds arguments before its data type.
        SectionLeavesMoreOpenThanIsBound = "section-leaves-more-open-than-is-bound" { open: u32, expected: Shown, binds: u32 },
        /// A section leaves more places open than the type that it is checked against binds arguments.
        SectionOfMorePlacesThanAreBound = "section-of-more-places-than-are-bound" { open: u32, bound: u32, expected: Shown },
    }
    ExpectedRecord {
        /// An `open` line opens a value that is of no record type, or of another than a front end says.
        OpenAtNoRecord = "open-at-no-record" { opens: Option<Thing>, actual: Shown },
        /// A record opens a field whose type is no declared record.
        OpenedFieldOfNoDeclaredRecord = "opened-field-of-no-declared-record" { actual: Shown },
        /// A record's pattern binds at a type that is no record type.
        PatternOfARecordAtNoRecord = "pattern-of-a-record-at-no-record" { expected: Shown },
        /// `.k` projects from something whose type is not determined yet.
        PositionAtAnOpenType = "position-at-an-open-type" { asked: u32, undetermined: Blank },
        /// `.k` projects from something that is of no `×` type and no record type.
        PositionAtNoProduct = "position-at-no-product" { asked: u32, actual: Shown },
        /// `.f` projects from something whose type is not determined yet.
        ProjectionAtAnOpenType = "projection-at-an-open-type" { field: Thing, undetermined: Blank },
        /// `.f` projects from something that is of no record type.
        ProjectionAtNoRecord = "projection-at-no-record" { field: Thing, actual: Shown },
        /// `record { … }` is checked against a type that is not determined yet.
        RecordValueAtAnOpenType = "record-value-at-an-open-type" { undetermined: Blank },
        /// `record { … }` is checked against a type that is no record type.
        RecordValueAtNoRecordType = "record-value-at-no-record-type" { expected: Shown },
        /// A tuple is checked against a declared record.
        TupleAtADeclaredRecord = "tuple-at-a-declared-record" { expected: Shown },
        /// A tuple is checked against a record type with no name whose fields have labels.
        TupleAtALabeledRecord = "tuple-at-a-labeled-record" { expected: Shown },
        /// A tuple is checked against a type that is not determined yet.
        TupleAtAnOpenType = "tuple-at-an-open-type" { undetermined: Blank },
        /// A tuple is checked against a type that is no `×` type and no record type.
        TupleAtNoProduct = "tuple-at-no-product" { expected: Shown },
        /// A tuple pattern binds at a record type with no name whose fields have labels.
        TuplePatternAtALabeledRecord = "tuple-pattern-at-a-labeled-record" { expected: Shown },
        /// A tuple pattern binds at a type that is no `×` type and no record type.
        TuplePatternAtNoProduct = "tuple-pattern-at-no-product" { expected: Shown },
    }
    ExpectedType {
        /// An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof.
        ArgumentOfAPrintedBlank = "argument-of-a-printed-blank" { blank: Place, argument_is: BinderSort },
        /// The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe.
        ArgumentOfARecursiveFieldInNoUniverse = "argument-of-a-recursive-field-in-no-universe" { argument: Option<Thing>, argument_is: Sortless, ty: Shown },
        /// The `B` of a V type `V r A B e` lies in no universe.
        BOfAVTypeInNoUniverse = "b-of-a-v-type-in-no-universe" { b_is: Sortless, ty: Shown },
        /// The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts.
        BaseOfASubtype = "base-of-a-subtype" { base_is: BinderSort },
        /// `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized.
        BinderSortAsATerm = "binder-sort-as-a-term" { written: BinderSort },
        /// A function type's codomain is one of the binder sorts.
        CodomainOfAFunctionType = "codomain-of-a-function-type" { codomain_is: BinderSort },
        /// A cofibration stands where a term's type is synthesized.
        CofibrationAsATerm = "cofibration-as-a-term",
        /// A component of `×`, or a field's type in `record { … }`, lies in no universe.
        ComponentInNoUniverse = "component-in-no-universe" { labeled: bool, component_is: Sortless, ty: Shown },
        /// The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe.
        FamilyOfAnExtensionTypeInNoUniverse = "family-of-an-extension-type-in-no-universe" { family_is: Sortless, ty: Shown },
        /// The type of a constructor's field that is not recursive lies in no universe.
        FieldOfAConstructorInNoUniverse = "field-of-a-constructor-in-no-universe" { field: Option<Thing>, field_is: Sortless, ty: Option<Shown> },
        /// The type of a field of a `record` declaration lies in no universe.
        FieldOfARecordInNoUniverse = "field-of-a-record-in-no-universe" { field: Thing, field_is: Sortless, ty: Shown },
        /// The type of an index of a `data` declaration lies in no universe.
        IndexInNoUniverse = "index-in-no-universe" { index: Option<Thing>, index_is: Sortless, ty: Option<Shown> },
        /// A `let` binds a dimension, a cofibration or a proof.
        LetBindsABinderSort = "let-binds-a-binder-sort" { binds: BinderSort, annotated: bool },
        /// The line of a `coe` is a line of types that lie in no universe.
        LineOfACoeInNoUniverse = "line-of-a-coe-in-no-universe" { line_is: Sortless, ty: Shown },
        /// The line of a `com` is a line of types that lie in no universe.
        LineOfAComInNoUniverse = "line-of-a-com-in-no-universe" { line_is: Sortless, ty: Shown },
        /// A term stands where a type is read, and its own type is no universe.
        NotAType = "not-a-type" { term: Shown, actual: Shown },
        /// The type of a parameter of a `data` or `record` declaration lies in no universe.
        ParameterInNoUniverse = "parameter-in-no-universe" { parameter: Option<Thing>, parameter_is: Sortless, ty: Option<Shown> },
        /// A parameter that the declarations of a `module _` block share lies in no universe, and a `data` or `record` declaration stands
        /// among them, whose parameter it becomes.
        ParameterOfABlockInNoUniverse = "parameter-of-a-block-in-no-universe" { parameter: Option<Thing>, parameter_is: Sortless, ty: Option<Shown> },
        /// A declared signature is one of the binder sorts.
        SignatureIsABinderSort = "signature-is-a-binder-sort" { signature_is: BinderSort },
        /// What stands after the colon of a `data` declaration does not end in `Type ℓ`.
        TypeOfADataDeclarationEndsOtherwise = "type-of-a-data-declaration-ends-otherwise",
        /// What stands after the colon of a `record` declaration is not `Type ℓ`.
        TypeOfARecordDeclarationIsNoUniverse = "type-of-a-record-declaration-is-no-universe",
        /// The type of an `axiom` is a pretype.
        TypeOfAnAxiomIsAPretype = "type-of-an-axiom-is-a-pretype" { axiom: Thing, as_written: bool },
        /// What follows the `in` of an `unfold … in` that is read as a type is in no universe.
        UnfoldInOfNoType = "unfold-in-of-no-type" { sort: Option<BinderSort> },
    }
    ImplicitNotDetermined {
        /// An argument of a definition that is marked `instance`, which its result type does not determine.
        ArgumentOfAnInstance = "argument-of-an-instance-not-determined-by-its-result" { instance: Thing },
        /// An implicit argument or field that is never inferred, whatever stands after it.
        ArgumentThatIsNeverInferred = "implicit-argument-that-is-never-inferred" { of: Thing, it_is: NeverInferred },
        /// An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine.
        WithNoName = "implicit-argument-with-no-name-not-determined" { of: Thing },
        /// The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The place is that
        /// argument's binder.
        InstanceEndsInAnArgument = "instance-ends-in-an-argument" { instance: Thing },
    }
    ImplicitRequired {
        /// An implicit argument that is left out is a dimension, a cofibration or a proof.
        ImplicitArgumentOfABinderSort = "implicit-argument-of-a-binder-sort" { binder: Thing, head: Thing, is: BinderSort },
        /// An instance argument is left out, and the look-up does not fill it.
        /// `forced_to`: what the types have decided for it, if they have.
        InstanceIsNotFilled = "instance-is-not-filled" { binder: Thing, head: Thing, wanted: Shown, why: Box<NotFilled>, forced_to: Option<Shown> },
        /// An `open` line opens a name, or a projection of one, whose instance argument is left out.
        InstanceOfAnOpenedName = "instance-of-an-opened-name" { binder: Thing, head: Thing },
    }
    Internal {
        /// The kernel refuses a definition that antt derives for a `data` declaration, and not for a limit.
        DerivedDefinitionRejectedByTheKernel = "derived-definition-rejected-by-the-kernel" { definition: Thing, sentence: Said },
        /// An internal check of antt's failed while a declaration was elaborated, and its task stopped there.
        ElaborationStoppedOnAnInternalCheck = "elaboration-stopped-on-an-internal-check" { what: &'static str, at: Option<Place> },
        /// A call whose shape is checked against a type, and the tactic answered with a term and a type of its own.
        TacticGaveATypeWhereItIsChecked = "tactic-gave-a-type-where-it-is-checked" { tactic: Thing },
        /// A call whose shape states its own type, and the tactic answered with a term alone.
        TacticGaveNoTypeWhereItStatesOne = "tactic-gave-no-type-where-it-states-one" { tactic: Thing },
        /// An invariant of the elaborator's own does not hold. (A report has words alone for it, and no code.)
        Invariant = "internal-invariant" { what: &'static str },
    }
    KernelRejected {
        /// A face of an extension type, over its own dimensions alone, can never hold.
        DeadFaceOfAnExtensionType = "dead-face-of-an-extension-type" { face: Shown },
        /// The kernel refuses a definition that antt derives for a `data` declaration, because it stands at too large a universe level: the
        /// derived definitions stand a level above the type.
        DerivedDefinitionAtTooLargeALevel = "derived-definition-at-too-large-a-level" { definition: Thing, sentence: Said },
        /// A definition that antt derives for a `data` declaration met a limit, as it was built or as the kernel checked it.
        DerivedDefinitionMetALimit = "derived-definition-met-a-limit" { definition: Thing, limit: Option<Limit>, sentence: Said },
        /// A limit was met while it was decided which fields depend on which. `asked`: the constructor, the later field and the earlier one.
        PreparingTheDerivedDefinitionsMetALimit = "preparing-the-derived-definitions-met-a-limit" { data: u32, limit: Limit, asked: Option<(u32, (u32, u32))> },
        /// A limit was met while a declaration was elaborated. antt could not tell whether the text is right.
        ElaborationMetALimit = "elaboration-met-a-limit" { met: Limit, stopped: Box<Stopped> },
        /// The empty system stands at a partial type `[ψ] → A` whose ψ does not hold already.
        EmptySystemAtAPartialType = "empty-system-at-a-partial-type" { needed: Shown },
        /// The empty system stands at a partial type `[ψ] → A` whose ψ holds already.
        EmptySystemWhereOneMustBeDefined = "empty-system-where-one-must-be-defined" { needed: Shown },
        /// A face of an extension type mentions a cofibration variable.
        /// `of`: the extension type; `face`, `family`: as elaborated, under its dimensions.
        FaceMentionsACofibrationVariable = "face-mentions-a-cofibration-variable" { of: Place, face: Shown, family: Shown },
        /// A face of an extension type mentions a dimension that is bound outside the type.
        FaceMentionsAnOuterDimension = "face-mentions-an-outer-dimension" { of: Place, face: Shown, family: Shown },
        /// The faces of a system at a partial type `[ψ] → A` do not cover ψ, which has one branch.
        FacesDoNotCoverAPartialType = "faces-do-not-cover-a-partial-type" { needed: Shown },
        /// The faces of a system at a partial type `[ψ] → A` do not cover some of the several branches of ψ.
        FacesDoNotCoverBranchesOfAPartialType = "faces-do-not-cover-branches-of-a-partial-type" { needed: Shown, bare: Vec<Shown> },
        /// The faces of a system that stands as a term or as a type do not cover the context.
        FacesDoNotCoverTheContext = "faces-do-not-cover-the-context" { together: Shown },
        /// The faces of a system at a partial type `[ψ] → A` whose ψ holds already do not cover the context.
        FacesDoNotCoverWhereOneMustBeDefined = "faces-do-not-cover-where-one-must-be-defined" { needed: Shown },
        /// An `hcom` is checked against a pretype.
        HcomInAPretype = "hcom-in-a-pretype" { expected: Shown },
        /// The kernel refuses a term or a declaration, or meets a limit while it checks one.
        RefusedByTheKernel = "refused-by-the-kernel" { refused: Box<Refused> },
        /// A `vin` is written at another dimension than the V type that it is checked against has.
        VinAtAnotherDimension = "vin-at-another-dimension" { written: Shown, of_the_type: Shown },
        /// A `vproj` is written at another dimension than the V type of what it projects from has.
        VprojAtAnotherDimension = "vproj-at-another-dimension" { written: Shown, of_the_type: Shown },
    }
    LevelTooLarge {
        /// A level that the text leaves to antt comes out at `least` or more, which is above `most`, the kernel's bound.
        InferredBeyondTheBound = "inferred-level-beyond-the-bound" { least: u64, most: u64 },
        /// A written level, or a part of one, comes out above `most`, the kernel's bound for written levels.
        BeyondTheBoundForWrittenLevels = "level-beyond-the-bound-for-written-levels" { most: u64 },
    }
    NestedRecursion {
        /// A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed
        /// by.
        InsideAnotherType = "nested-recursion" { written: Place },
    }
    NotASignature {
        /// A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit.
        BinderOfARecursiveFieldNotExplicit = "binder-of-a-recursive-field-not-explicit" { binder: Option<Thing>, written: NotExplicit },
        /// After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the
        /// boundary stand bare.
        BoundaryInParentheses = "boundary-in-parentheses" { dimensions: Vec<Thing> },
        /// The line of an `fcoe` in a face is headed by something other than a type being declared.
        CoeAlongAnotherType = "coe-in-a-face-along-another-type" { position: Thing },
        /// The line of an `fcoe` in a face lies in another type of the `mutual` block than its position.
        CoeLeavesItsSort = "coe-in-a-face-leaves-its-sort" { position: Thing, line_in: Thing },
        /// A coercion stands in a face at a position whose type has no indices.
        CoeWithoutIndices = "coe-in-a-face-without-indices" { position: Thing },
        /// A `com` stands in a face.
        ComInAFace = "com-in-a-face" { position: Thing, indices: u32 },
        /// An `hcom` or an `fcoe` in a face is applied to arguments.
        CompositionAppliedInAFace = "composition-applied-in-a-face" { coercion: bool, arguments: u32 },
        /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than
        /// the field has arguments.
        CompositionShortOfTheArgumentsOfAField = "composition-short-of-the-arguments-of-a-field" { constructor: Thing, nth_field: u32, arguments: u32, bound: u32 },
        /// A point constructor's type does not end in the type that it is declared under.
        DoesNotEndInItsType = "constructor-does-not-end-in-its-type" { declared: Thing, mentions_a_declared_type: bool },
        /// A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are.
        EndsInADefinition = "constructor-ends-in-a-definition" { definition: Thing, declared: Thing, why: NoPathType },
        /// A constructor's type ends in a section of an operator, `(x ≡◌)`.
        EndsInASection = "constructor-ends-in-a-section" { operator: Thing, declared: Thing },
        /// A constructor's type ends in another type of the `mutual` block than the one that it is declared under.
        EndsInASibling = "constructor-ends-in-a-sibling" { declared_under: Thing, ends_in: Thing },
        /// A constructor's type ends in an item applied that antt does not take for a definition.
        EndsInAnotherItem = "constructor-ends-in-another-item" { head: Thing, declared: Thing },
        /// A face is headed by a constructor of an admitted data type.
        ConstructorOfAnotherTypeInAFace = "constructor-of-another-type-in-a-face" { head: Place },
        /// A face is headed by a definition.
        DefinitionInAFace = "definition-in-a-face" { definition: Thing },
        /// In a constructor's type a binder at or after the first dimension is not explicit.
        DimensionNotExplicit = "dimension-not-explicit" { binder: Option<Thing>, written: NotExplicit, is_a_dimension: bool },
