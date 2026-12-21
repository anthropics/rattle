// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `TypeMismatch`: something has another type, or another form, than the one that is wanted where it stands.

use super::clauses::{
    BinderSort, OnlyLines, Open, Operator, PairThatWaited, PrintingMetALimit, SidesThatWaited,
    Undetermined, Waited, a_record_is_taken_apart_so, dimension_names, its_fields_are, labels,
    the_nearest_field,
};
use super::matches::{Cut, Entry, Of, Valued};
use super::reason::Reason;
use super::{NamedItem, Quoted, ShownLevel, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in TypeMismatch {
    /// The type written on a binder of a λ is another than the function's domain at that binder.
    AnnotationAgainstTheDomain = "annotation-against-the-domain" {
        /// the domain
        expected: ShownTerm,
        /// the annotation
        actual: ShownTerm,
        reason: Reason,
    },
    /// Inside a block, or under a `mod … where` line, a constructor of one of its data types is written by its bare name, and the expected type has other parameters than the block's.
    BareConstructorAtOtherParameters = "bare-constructor-at-other-parameters" {
        constructor: Box<NamedItem>,
        expected: ShownTerm,
        /// how it is written at other parameters; none: antt knows no text for that
        whole: Option<Quoted>,
        /// a list literal stands for the name
        unwritten: bool,
        /// antt read the text for a front end, which has the paths that this lends
        guest: bool,
        reason: Reason,
    },
    /// A binder of a λ is annotated with the proofs of a cofibration.
    BinderAnnotatedAsAProof = "binder-annotated-as-a-proof",
    /// In a face, at an infinitary field of an earlier constructor, a binder of the λ is no plain name. The error's place is the whole λ.
    BinderOfAnInfinitaryFieldIsNoName = "binder-of-an-infinitary-field-is-no-name" {
        /// which of the λ's binders, from 1
        nth_binder: usize,
    },
    /// What a tactic has chosen for a blank in its list is another term than what the checks that waited have found.
    ChosenByATactic = "chosen-by-a-tactic" {
        /// what the checks found
        expected: ShownTerm,
        /// what the call chose
        actual: ShownTerm,
        reason: Reason,
    },
    /// Something that is no cofibration stands as the argument of a function from `𝔽`.
    CofibrationExpected = "cofibration-expected" {
        /// it is a variable, of another type than `𝔽`
        a_variable: bool,
    },
    /// A variable stands in a cofibration, and its type is not `𝔽`.
    CofibrationVariableExpected = "cofibration-variable-expected" { actual: ShownTerm, reason: Reason },
    /// A variable stands in a cofibration, and its type is not determined yet. Whatever it becomes, it is a type in some universe, and never `𝔽`.
    CofibrationVariableOfAnOpenType = "cofibration-variable-of-an-open-type" { waits_on: Box<Open> },
    /// The line of a `com`, at the dimension where the `com` ends, is another type than the one that is expected.
    ComLandsElsewhere = "com-lands-elsewhere" { actual: ShownTerm, expected: ShownTerm, reason: Reason },
    /// A comparison had to wait for a metavariable, and failed once that was solved, or when it was run again at the end of the declaration. The error's place is where the comparison
    /// was made. (An error of this finding can be of another kind than `TypeMismatch`: it keeps the kind under which the comparison was made.)
    ComparisonFailedAfterWaiting = "comparison-failed-after-waiting" {
        pair: Box<PairThatWaited>,
        /// the solver's
        reason: Reason,
        waited: Box<Waited>,
    },
    /// A constructor of one data type is checked against a type headed by a metavariable, which cannot be that data type.
    ConstructorBuildsAnotherType = "constructor-builds-another-type" {
        constructor: Box<NamedItem>,
        builds: Box<NamedItem>,
        expected: ShownTerm,
        reason: Reason,
    },
    /// A point constructor, with the variables that the expected type's binders give it, does not take all of those binders.
    ConstructorDoesNotFitTheBinders = "constructor-does-not-fit-the-binders" {
        constructor: NamedItem,
        /// the arguments that are written
        written: usize,
        /// the places that a section leaves open
        left_open: usize,
        bound: Bound,
        counts: Box<Fields>,
        /// how many of the binders it takes
        takes: usize,
    },
    /// A point constructor is given fewer arguments than it has fields, and the expected type's binders do not make up for them.
    ConstructorGivenTooFewArguments = "constructor-given-too-few-arguments" {
        constructor: NamedItem,
        written: usize,
        counts: Box<Fields>,
        bound: Bound,
    },
    /// A constructor is η-expanded over the expected type's binders, and one of them has another type than the place that it fills.
    ConstructorUsedAsAFunction = "constructor-used-as-a-function" {
        constructor: NamedItem,
        place: FilledByABinder,
        /// the type of the place
        wants: ShownTerm,
        /// the binder's type
        binds: ShownTerm,
        reason: Reason,
    },
    /// In a face, an earlier path constructor is given one of its dimensions by a name, or as level arguments.
    DimensionArgumentInAFaceNotPlain = "dimension-argument-in-a-face-not-plain" { constructor: NamedItem },
    /// A binder at an extension type is annotated with something other than `𝕀`.
    DimensionBinderAnnotatedOtherwise = "dimension-binder-annotated-otherwise",
    /// In a clause, a pattern `{x = p}` stands where a dimension of an extension type in the function's signature is bound.
    DimensionBoundByAnImplicitPattern = "dimension-bound-by-an-implicit-pattern" {
        arity: usize,
        /// the name that the pattern gives, `x`
        written: NamedItem,
    },
    /// Something that is no dimension stands where one is read.
    DimensionExpected = "dimension-expected" { found: NoDimension },
    /// A constructor's type ends in a path-type definition whose endpoints are implicit arguments, and leaves one out. (No text is known to reach it: nothing determines such an
    /// implicit, so the definition is refused where it is declared.)
    EndpointsOfAPathTypeLeftImplicit = "endpoints-of-a-path-type-left-implicit" { path_type: NamedItem },
    /// The equivalence that a `vproj` is given is not the one in the V type of what it projects from.
    EquivalenceOfAVprojIsAnother = "equivalence-of-a-vproj-is-another" {
        given: ShownTerm,
        of_the_type: ShownTerm,
        reason: Reason,
    },
    /// A path constructor is η-expanded over the expected type's binders, and has run out of arguments and dimensions before they have.
    ExpectedTypeBindsMoreThanTheConstructorTakes = "expected-type-binds-more-than-the-constructor-takes" {
        constructor: NamedItem,
        /// the type of the constructor applied to what is written
        has: ShownTerm,
        /// the binders that are left
        remaining: usize,
        /// what the expected type ends in
        reaching: ShownTerm,
        reason: Reason,
    },
    /// A constructor's type ends in a path-type definition that takes its family in another universe than the declaration's.
    FamilyOfAPathTypeInAnotherUniverse = "family-of-a-path-type-in-another-universe" {
        path_type: NamedItem,
        takes_it_in: ShownLevel,
        /// the type that the constructor is declared under
        declared: Box<NamedItem>,
        is_in: ShownLevel,
    },
    /// The parameters of the data type vary along the line of an `fcoe`.
    FcoeVariesTheParameters = "fcoe-varies-the-parameters" {
        data_type: Box<NamedItem>,
        /// the line
        actual: ShownTerm,
        /// the line's dimension
        dimension: Box<NamedItem>,
        /// the line with its parameters taken where the dimension is 0
        expected: ShownTerm,
        reason: Reason,
    },
    /// A record value gives one field twice.
    FieldGivenTwice = "field-given-twice" { field: NamedItem },
    /// `record r { … }` gives a field whole, and by another label a field inside it.
    FieldGivenWholeAndInPart = "field-given-whole-and-in-part" {
        field: NamedItem,
        /// the label that leads inside it
        part: NamedItem,
    },
    /// `.f` projects from a `×` type.
    FieldNameAtAProduct = "field-name-at-a-product" { field: NamedItem, of: ShownTerm, reason: Reason },
    /// A record has a field named like a field of a record that it opens, directly or through others.
    FieldNamedLikeAnOpenedOne = "field-named-like-an-opened-one" {
        field: NamedItem,
        /// the opened record that has a field of that name
        record: Box<NamedItem>,
    },
    /// A record's pattern names one field twice. (The scope checker refuses this of a text; a front end's tree may hold it.)
    FieldTwiceInAPattern = "field-twice-in-a-pattern" { field: NamedItem },
    /// A pattern, a projection or an `open` names a field that a record type with no name has not. Where several are, the first. (A record VALUE that gives such a field:
    /// [`Finding::NotAField`].)
    HasNoField = "has-no-field" {
        of: ShownTerm,
        label: NamedItem,
        named_by: FieldNamedBy,
        /// those that it has
        fields: Vec<NamedItem>,
        reason: Reason,
    },
    /// An implicit argument that is left out stands behind a face that the context does not entail.
    ImplicitBehindAFaceThatDoesNotHold = "implicit-behind-a-face-that-does-not-hold" { implicit: NamedItem, face: ShownTerm },
    /// A binder at an extension type is an implicit one, `{x}`.
    ImplicitBinderAtAnExtensionType = "implicit-binder-at-an-extension-type" { written: NamedItem },
    /// A pattern `{x = p}` names an implicit that an earlier pattern has named, and there is no further one of that name for it to take.
    ImplicitNamedAgain = "implicit-named-again" {
        implicit: NamedItem,
        /// the function or constructor whose implicit it is
        of: NamedItem,
        /// an explicit argument, and not the type's end, stopped the search for a further one
        before_the_next_explicit: bool,
        /// of which match it is a refusal, where the compiler of matches finds it: in a constructor's pattern
        in_the_match: Option<Box<Of>>,
    },
    /// An argument, a pattern or a λ's binder names an implicit argument in `{ }` whose binder has `⦃ ⦄`, or the other way round.
    InOtherBrackets = "in-other-brackets" {
        /// the binder, which tells the brackets to write
        binder: NamedItem,
        /// it is a pattern or a λ's binder, which may be the name alone
        binds: bool,
    },
    /// A constructor's target has another index than the expected type, at the first position where the two differ or cannot be told yet.
    IndexOfAConstructor = "index-of-a-constructor" {
        constructor: Box<NamedItem>,
        /// the constructor's index
        lands_at: ShownTerm,
        /// which index, counted from 1
        position: usize,
        expected: ShownTerm,
        /// the expected type as the data type that it is, where it is written otherwise and that is short enough to say
        as_data: Option<ShownTerm>,
        /// the expected type's index
        wanted: ShownTerm,
        reason: Reason,
    },
    /// A variable stands where a dimension is read, and its type is not `𝕀`.
    IntervalVariableExpected = "interval-variable-expected" { actual: ShownTerm, reason: Reason },
    /// A variable stands where a dimension is read, and its type is not determined yet. Whatever it becomes, it is a type in some universe, and never `𝕀`.
    IntervalVariableOfAnOpenType = "interval-variable-of-an-open-type" { waits_on: Box<Open> },
    /// `record r { … }` keeps a field of `r` whose type names a field that is given anew, and there the field's type is another.
    KeptFieldHasAnotherType = "kept-field-has-another-type" {
        field: NamedItem,
        /// the earlier field that its type names
        names: Box<NamedItem>,
        /// the field's type beside the fields that are given
        expected: ShownTerm,
        /// its type in `r`
        actual: ShownTerm,
        reason: Reason,
        /// the update gives fields inside it
        in_part: bool,
    },
    /// A constructor's type ends in a path-type definition whose level argument is written, and is another level than the declaration's.
    LevelArgumentOfAPathTypeIsAnother = "level-argument-of-a-path-type-is-another" {
        path_type: NamedItem,
        /// the type that the constructor is declared under
        declared: Box<NamedItem>,
        is_in: ShownLevel,
        given: ShownLevel,
    },
    /// Level arguments `{ℓ}` stand after another argument.
    LevelArgumentsNotAfterTheName = "level-arguments-not-after-the-name",
    /// A constructor pattern stands where the match's equations have decided a value that has no constructor at its head (the matches specification, 4.7, 12.5).
    MatchConstructorPatternAtADecidedValue = "match-constructor-pattern-at-a-decided-value" {
        of: Box<Of>,
        /// the value that the equations have decided, with its type
        slot: Box<Valued>,
    },
    /// A constructor pattern or a tuple pattern stands at a dimension, which a pattern binds and does not match (the matches specification, 15.5).
    MatchPatternAtADimension = "match-pattern-at-a-dimension" {
        of: Box<Of>,
        /// the dimension at which the pattern stands
        entry: Box<Entry>,
    },
    /// A record value at a record type with no name lacks a field: `field` is the first, `fields` are all that the type has.
    MissingField = "missing-field" { field: NamedItem, of: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    /// A record value at a declared record lacks fields. All of them are named. (At a record type with no name: [`Finding::MissingField`].)
    MissingFieldsOfARecord = "missing-fields-of-a-record" { record: NamedItem, fields: Vec<NamedItem> },
    /// The motive of an `elim … as`, at what is matched on, gives another type than the one that is expected of the `elim`. The error's place is the motive.
    MotiveGivesAnotherType = "motive-gives-another-type" {
        expected: ShownTerm,
        /// what the motive gives
        actual: ShownTerm,
        reason: Reason,
    },
    /// The motive of an `elim … as` is a name, a projection or an application, and its type is not that of a motive for what is matched on. The error's place is the motive.
    MotiveHasAnotherType = "motive-has-another-type" { expected: ShownTerm, actual: ShownTerm, reason: Reason },
    /// An `elim … as` has several motives, and they are not as many as the types that are declared together with the type of what it matches on. The error's place is the motives after the first.
    MotivesAreNotOneForEachType = "motives-are-not-one-for-each-type" {
        /// how many motives are written
        written: usize,
        /// the types, in the order of their declaration: one, or those of a `mutual` block
        types: Vec<NamedItem>,
    },
    /// A `data` declaration of a `mutual` block makes other parameters implicit, or under other names, than the first.
    MutualDataDifferInImplicitParameters = "mutual-data-differ-in-implicit-parameters" {
        declared: NamedItem,
        /// the first `data` declaration of the block
        first: Box<NamedItem>,
        /// the first parameter in which they differ, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
    },
    /// A `data` declaration of a `mutual` block declares another list of level parameters than the first.
    MutualDataDifferInLevelParameters = "mutual-data-differ-in-level-parameters" {
        declared: NamedItem,
        /// its level parameters, as it writes them
        levels: Vec<NamedItem>,
        /// the first `data` declaration of the block
        first: Box<NamedItem>,
        first_levels: Vec<NamedItem>,
    },
    /// A `data` declaration of a `mutual` block has another number of parameters than the first.
    MutualDataDifferInTheNumberOfParameters = "mutual-data-differ-in-the-number-of-parameters" {
        declared: NamedItem,
        /// how many parameters it has, those of the enclosing `mod _` blocks counted; so for `first_takes`
        takes: usize,
        /// the first `data` declaration of the block
        first: Box<NamedItem>,
        first_takes: usize,
    },
    /// A parameter of a `data` declaration of a `mutual` block has another type than the first declaration's at that position.
    MutualDataDifferInTheTypeOfAParameter = "mutual-data-differ-in-the-type-of-a-parameter" {
        declared: Box<NamedItem>,
        /// the first `data` declaration of the block
        first: Box<NamedItem>,
        /// which parameter, from 1, those of the enclosing `mod _` blocks counted
        nth: usize,
        /// the first declaration's
        expected: ShownTerm,
        actual: ShownTerm,
        reason: Reason,
    },
    /// A `data` declaration of a `mutual` block ends in another universe than the first.
    MutualDataInDifferentUniverses = "mutual-data-in-different-universes" {
        declared: NamedItem,
        ends_in: ShownLevel,
        /// the first `data` declaration of the block
        first: Box<NamedItem>,
        first_ends_in: ShownLevel,
    },
    /// A function of a `mutual` block declares another list of level parameters than the first.
    MutualFunctionsDifferInLevelParameters = "mutual-functions-differ-in-level-parameters" {
        declared: NamedItem,
        /// its level parameters, as it writes them
        levels: Vec<NamedItem>,
        /// the first function of the block
        first: Box<NamedItem>,
        first_levels: Vec<NamedItem>,
    },
    /// The result type of a function of a `mutual` block lives in another universe than those of the functions before it.
    MutualFunctionsInDifferentUniverses = "mutual-functions-in-different-universes" {
        function: NamedItem,
        /// the first function of the block, whose result type's universe the block's motives have
        first: Box<NamedItem>,
        /// a cut that parts the two, if there is one
        parted: Option<Box<Cut>>,
    },
    /// `{x = e}` gives an implicit argument that the application's expected type has determined already, as something else.
    NamedImplicitAlreadyDetermined = "named-implicit-already-determined" {
        given: NamedItem,
        written: ShownTerm,
        known: ShownTerm,
        reason: Reason,
    },
    /// In a face, an earlier constructor is given an argument by a name, or level arguments, where an explicit field's argument is expected.
    NamedOrLevelArgumentInAFace = "named-or-level-argument-in-a-face" {
        constructor: NamedItem,
        /// which of the constructor's fields, from 1
        nth_field: usize,
        /// the name that the argument is given by; none: it is level arguments
        named: Option<Box<NamedItem>>,
    },
    /// A constructor is given `{x = …}` where its next field is explicit, or after its last field.
    NamesNoImplicitField = "names-no-implicit-field" {
        written: NamedItem,
        /// its data type has a parameter of that name
        a_parameter: bool,
    },
    /// An argument `{x = e}` is given where what is applied takes no implicit argument of that name at that point.
    NoImplicitArgumentOfThatName = "no-implicit-argument-of-that-name" {
        given: NamedItem,
        /// the call has a parameter of that name, of a `mod _` block around it, as an argument already
        the_block_gives_it: bool,
        /// what is applied is the value of a record that has a field of that name
        names_a_field: bool,
        /// the implicit arguments that can be given at that point
        expected: Vec<NamedItem>,
    },
    /// A name stands in a cofibration, and is no variable that the kernel's context has there.
    NotACofibrationVariable = "not-a-cofibration-variable",
    /// A record value at a record type with no name gives a field that is none of the type's `fields`. (At a declared record: [`Finding::NotAFieldOfTheRecord`].)
    NotAField = "not-a-field" { label: NamedItem, of: ShownTerm, fields: Vec<NamedItem>, reason: Reason },
    /// A record value at a declared record gives a field that the record has not.
    NotAFieldOfTheRecord = "not-a-field-of-the-record" {
        label: NamedItem,
        record: Box<NamedItem>,
        /// the record's fields, and in an update those behind the fields that it opens
        fields: Vec<NamedItem>,
        /// the fields that lead to the nearest record further in that has the label, the outermost first; empty if none is found
        further_in: Vec<NamedItem>,
        /// the value is an update, `record r { … }`, whose labels may be dotted
        an_update: bool,
    },
    /// A numeral is checked against a native extension's type, and the extension does not read it.
    NotALiteralOfTheExtension = "not-a-literal-of-the-extension" { extension: NamedItem, digits: Quoted },
    /// A name stands where a dimension is read, and is no variable that the kernel's context has there.
    NotAnIntervalVariable = "not-an-interval-variable",
    /// A numeral is checked against a type that gives numerals no meaning.
    NumeralHasNoMeaning = "numeral-has-no-meaning" { digits: Quoted, expected: ShownTerm, reason: Reason },
    /// A parameter that a block of declarations shares (in antt's text, of `mod _`) has no name. (No text is known to reach it: none writes such a parameter. A front end's tree can.)
    ParameterOfABlockWithoutAName = "parameter-of-a-block-without-a-name",
    /// A parameter of a `data` or `record` declaration has no name. (No text is known to reach it: none writes such a parameter. A front end's tree can.)
    ParameterWithoutAName = "parameter-without-a-name",
    /// A partial element is used where the context does not entail the cofibration that it is defined on.
    PartialElementOffItsFace = "partial-element-off-its-face" { defined_on: ShownTerm },
    /// A constructor's type ends in a path-type definition that lacks an explicit argument.
    PathTypeGivenTooFewArguments = "path-type-given-too-few-arguments" {
        path_type: NamedItem,
        /// the first of its arguments that is missing, from 1, the implicit ones counted and those of the enclosing `mod _` blocks not
        nth: usize,
    },
    /// A constructor's type ends in a path-type definition applied to more than it takes. The error's place is the first argument too many.
    PathTypeGivenTooManyArguments = "path-type-given-too-many-arguments" { path_type: NamedItem },
    /// A constructor's type ends in a path-type definition whose family or endpoints are parameters of the `mod _` block that it shares with the declaration.
    PathTypeOverTheParametersOfABlock = "path-type-over-the-parameters-of-a-block" { path_type: NamedItem },
    /// A tuple pattern or a record's pattern binds where the function's domain is a binder sort.
    PatternAtABinderSort = "pattern-at-a-binder-sort" { domain_is: BinderSort },
    /// A binder at an extension type is a pattern.
    PatternAtAnExtensionType = "pattern-at-an-extension-type",
    /// A record's pattern binds a name to a field that takes implicit arguments.
    PatternBindsAFieldWithImplicits = "pattern-binds-a-field-with-implicits" { field: NamedItem },
    /// In a clause, a pattern `{x = p}` stands where the function's signature has no implicit of that name.
    PatternNamesNoImplicit = "pattern-names-no-implicit" {
        written: NamedItem,
        /// the function
        of: NamedItem,
        /// the position of the signature that the clause's patterns have reached, from 1
        nth: usize,
        /// the implicit arguments of the signature that a pattern `{x = p}` can name where this one stands, in order: those behind what the clause's patterns have placed, up to the next explicit
        /// argument; as far as they were found
        here: Vec<NamedItem>,
    },
    /// A record's pattern leaves out a field of the type: `field` is the first, `fields` are all that the type has.
    PatternOfARecordLeavesOutAField = "pattern-of-a-record-leaves-out-a-field" { of: ShownTerm, field: NamedItem, fields: Vec<NamedItem>, reason: Reason },
    /// A section leaves a place open, and the type that it is checked against binds another type for the place than the operator takes there.
    PlaceOfASectionAgainstItsBinder = "place-of-a-section-against-its-binder" {
        of: Operator,
        wants: ShownTerm,
        binds: ShownTerm,
        reason: Reason,
    },
    /// A constructor of a data type with no parameters, levels or indices is checked against a type headed by a metavariable, which cannot be that data type.
    PlainConstructorBuildsAnotherType = "plain-constructor-builds-another-type" {
        expected: ShownTerm,
        /// the constructor's data type
        actual: ShownTerm,
        reason: Reason,
    },
    /// A point constructor is checked against an extension type into its data type.
    PointConstructorAtAPath = "point-constructor-at-a-path" {
        constructor: NamedItem,
        /// its data type, which the extension type ends in
        of: ShownTerm,
        /// the extension type is a path type, and the constructor has one explicit field
        may_be_mapped: bool,
        reason: Reason,
    },
    /// A point constructor is checked against a type that ends, beneath dimensions, in a type not determined yet.
    PointConstructorAtATypeEndingInAPath = "point-constructor-at-a-type-ending-in-a-path" {
        constructor: NamedItem,
        expected: ShownTerm,
        /// the binders and dimensions that the expected type has before that
        binders: usize,
        reason: Reason,
    },
    /// A type expression that is a pretype stands where a term's type is synthesized.
    PretypeAsATerm = "pretype-as-a-term" { only_lines: Option<OnlyLines> },
    /// The text has another type than the one expected of it, and a limit was met while antt made the two types ready to print: so the refusal does not show them.
    PrintingTheTwoTypesMetALimit = "printing-the-two-types-met-a-limit" { cut_short: Box<PrintingMetALimit> },
    /// `.k` projects from a `×` type of `k` components or fewer.
    ProductHasFewerComponents = "product-has-fewer-components" { asked: u32, has: usize, of: ShownTerm, reason: Reason },
    /// The domain of a function type is the proofs of a cofibration, and its binder has a name: `(o : [φ]) → B`.
    ProofOfACofibrationNamed = "proof-of-a-cofibration-named" {
        name: NamedItem,
        /// the domain, as it is written
        domain: Quoted,
    },
    /// A quoted text is checked against a type that gives it no meaning.
    QuotedTextHasNoMeaning = "quoted-text-has-no-meaning" {
        /// the text, with its quotation marks
        written: Quoted,
        expected: ShownTerm,
        /// the native extension that the type is bound to, which does not read the text; none: the type is bound to no extension
        not_read_by: Option<NamedItem>,
        reason: Reason,
    },
    /// `.f` projects from a declared record that has no such field.
    RecordHasNoField = "record-has-no-field" {
        record: Box<NamedItem>,
        field: NamedItem,
        elsewhere: Box<FieldElsewhere>,
        /// those of its fields that can be named here, then those of the record that it opens, and so on
        fields: Vec<NamedItem>,
    },
    /// What a record opens leads to one record twice. The error's place is the opened field that leads to it again.
    RecordOpenedTwice = "record-opened-twice" { record: Box<NamedItem> },
    /// In a face, a recursive field of the constructor is given an argument by a name, or level arguments.
    RecursiveFieldInAFaceAppliedOtherwise = "recursive-field-in-a-face-applied-otherwise" { field: NamedItem },
    /// In a face, an earlier path constructor is given a recursive field of the constructor where one of its dimensions is expected.
    RecursiveFieldWhereADimensionIsExpected = "recursive-field-where-a-dimension-is-expected" {
        constructor: NamedItem,
        field: NamedItem,
    },
    /// A section leaves a place open where its operator takes a dimension, and the type that it is checked against binds something else for the place.
    SectionTakesADimension = "section-takes-a-dimension" {
        of: Operator,
        /// the operator's type at that place, an extension type
        at: ShownTerm,
        binds: ShownTerm,
        reason: Reason,
    },
    /// Level arguments are written after something that takes none.
    TakesNoLevelArguments = "takes-no-level-arguments" { after: Unleveled },
    /// What a `tcoe` moves has another type than the one at which the line begins.
    TcoeBeginsElsewhere = "tcoe-begins-elsewhere" {
        actual: ShownTerm,
        /// where the line begins, at the indices of what is moved
        expected: ShownTerm,
        reason: Reason,
    },
    /// A constructor that states its own type is written with more explicit arguments than it has explicit fields.
    TooManyArgumentsForAConstructor = "too-many-arguments-for-a-constructor" {
        constructor: NamedItem,
        explicit_fields: usize,
        written: usize,
    },
    /// A constructor that is checked against its data type is written with arguments beyond its last field, the first of them not named. The error stands at that one.
    TooManyArgumentsForThisConstructor = "too-many-arguments-for-this-constructor" {
        /// its fields, implicit ones too
        fields: usize,
        /// the implicit ones among them that the text leaves out
        implicit_left_out: usize,
        /// the places that are written, or left open by a section
        written: usize,
    },
    /// A tuple that is no pair is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`.
    TupleAtACompositeType = "tuple-at-a-composite-type" { components: usize },
    /// A tuple has another number of components than its type.
    TupleOfAnotherLength = "tuple-of-another-length" { written: usize, wanted: usize, expected: ShownTerm, reason: Reason },
    /// A tuple pattern binds at a declared record.
    TuplePatternAtADeclaredRecord = "tuple-pattern-at-a-declared-record" { record: NamedItem },
    /// A tuple pattern has another number of components than the `×` type that it binds at.
    TuplePatternOfAnotherLength = "tuple-pattern-of-another-length" {
        written: usize,
        expected: ShownTerm,
        wanted: usize,
        reason: Reason,
        /// of which match it is a refusal, where the compiler of matches finds it: in a clause or a case
        in_the_match: Option<Box<Of>>,
        /// in that match: the argument or field that the pattern stands at, where it is a variable of the match
        matched: Option<Box<Entry>>,
    },
    /// Two records behind what a record opens have a field of one name. The error's place is the opened field that leads to the second.
    TwoOpenedFieldsNamedAlike = "two-opened-fields-named-alike" { field: NamedItem, first: Box<NamedItem>, record: Box<NamedItem> },
    /// A path constructor, applied to what is written and to the expected type's binders, has another type than is expected.
    OfAPathConstructorApplication = "type-of-a-path-constructor-application" {
        expected: ShownTerm,
        actual: ShownTerm,
        /// it is still a function: it lacks fields or dimensions
        short_of_arguments: bool,
        reason: Reason,
    },
    /// A term has another type than the one that is expected where it stands.
    OfATerm = "type-of-a-term" {
        expected: ShownTerm,
        actual: ShownTerm,
        /// One of the two is an extension type of so many dimensions, and the other begins with as many functions from `𝕀`: a type and a pretype, between which nothing converts. The
        /// refusal then says how to pass between them, where the solver's reason would stand.
        a_cube_and_lines: Option<usize>,
        /// the clauses after the sentence: why the solver said "different", what is shown and what it stands for, what does not compute
        reason: Reason,
        /// one of the two is quoted only as far as `elab::SHOWN_STEPS` steps wrote it out
        quoted_so_far: bool,
    },
    /// A `vin` is checked against a type that is not determined yet.
    VinAtAnOpenType = "vin-at-an-open-type" { undetermined: Box<Undetermined> },
    /// A `vin` is checked against a type that is no V type.
    VinAtNoVType = "vin-at-no-v-type" { expected: ShownTerm, reason: Reason },
    /// The type of what a `vproj` projects from is not determined yet.
    VprojOfAnOpenType = "vproj-of-an-open-type" { undetermined: Box<Undetermined> },
    /// What a `vproj` projects from is an element of no V type.
    VprojOfNoVType = "vproj-of-no-v-type" { actual: ShownTerm, reason: Reason },
    /// A written level has a blank under `⊔`, and the level that is needed where it stands has come out below what is written beside the blank.
    WrittenLevelAboveWhatIsNeeded = "written-level-above-what-is-needed" {
        /// what the written level is at the least, whatever stands for its blank
        at_least: ShownLevel,
        needed: ShownLevel,
    },
    /// A `use` line gives a module another number of explicit arguments than its `mod … where` line binds.
    WrongNumberOfArgumentsForAModule = "wrong-number-of-arguments-for-a-module" {
        takes: usize,
        given: usize,
    },
    /// A name is given another number of level arguments than it has level parameters of its own.
    WrongNumberOfLevelArguments = "wrong-number-of-level-arguments" {
        of: NamedItem,
        takes: usize,
        given: usize,
        /// the prelude's item that is spelled as the text's word for it, and that it hides
        hides: Option<Box<NamedItem>>,
    },
}
}

shaped! {
/// What names a field of a record.
pub enum FieldNamedBy {
    /// a record's pattern
    PatternOfARecord,
    /// a projection, `.f` or `.3`
    Projection,
    /// the list of an `open`
    Open,
}
}

fn ticked(to: &mut Wording, item: &NamedItem) {
    to.words("`").name(item).words("`");
}

/// A level as `Type`'s argument: in brackets if it is compound.
fn as_an_argument(to: &mut Wording, level: &ShownLevel) {
    match level.as_str().contains(' ') {
        true => to.words("(").level(level).words(")"),
        false => to.level(level),
    };
}

shaped! {
/// The binders that were peeled off the expected type for a constructor's missing fields, by their names, the outermost first. Said as " (`x`, `y`)" after their number; not
/// at all if none of them has a name.
pub struct Bound(pub Vec<NamedItem>);
}

shaped! {
/// How many fields a constructor has.
pub struct Fields {
    /// all of them
    pub fields: usize,
    /// the implicit ones among them that the text leaves out, up to where the refusal was made
    pub implicit_left_out: usize,
}
}

shaped! {
/// What takes no level arguments.
pub enum Unleveled {
    /// a constructor: they are its data type's
    Constructor,
    /// a variable
    Variable,
    /// a `where`-bound function: it is at the enclosing declaration's own levels
    WhereBoundFunction,
    /// a hole
    Hole,
}
}

shaped! {
/// A place of a constructor that a binder of the expected type fills.
pub enum FilledByABinder {
    /// a path constructor's next argument
    NextArgument,
    /// the place that a section leaves open
    OpenPlace,
    /// a point constructor's next missing field
    NextMissingField,
}
}

impl Worded for Bound {
    fn word(&self, to: &mut Wording) {
        if self.0.iter().all(|name| name.spelled() == "_") {
            return;
        }
        to.words(" (").list(&self.0, ", ", ticked).words(")");
    }
}

impl Worded for Fields {
    fn word(&self, to: &mut Wording) {
        to.number(self.fields as u64).words(" field(s)");
        if self.implicit_left_out > 0 {
            to.words(", ")
                .number(self.implicit_left_out as u64)
                .words(" of them implicit and left out");
        }
    }
}

shaped! {
/// What stands where a dimension is read.
pub enum NoDimension {
    /// no explicit argument: `{x = …}` or level arguments, among a section's operands at an extension type
    NoOperand,
    /// the same, among the arguments of an application at an extension type
    NoArgument {
        /// which of the extension type's dimensions, counted from 1
        nth: usize,
        /// the extension type's dimensions
        arity: usize,
    },
    /// a name that is no variable of the context here
    NoVariableHere,
    /// a variable whose type is not determined yet; whatever that becomes, it lies in a universe
    VariableOfAnOpenType { waits_on: Box<Open> },
    /// a variable of another type
    VariableOfAnotherType { actual: ShownTerm, reason: Reason },
    /// the numeral `0` or `1`, which only another front end makes
    Number { digit: Quoted },
    /// `i ∧ j` or `i ∨ j`
    Connection,
    /// any other form
    AnotherForm,
}
}

impl Worded for NoDimension {
    fn word(&self, to: &mut Wording) {
        match self {
            NoDimension::NoOperand => {
                to.words("a dimension is expected here");
            }
            NoDimension::NoArgument { nth, arity } => {
                to.words("a dimension is expected here: this is argument ")
                    .number(*nth as u64)
                    .words(" of an application at a ")
                    .number(*arity as u64)
                    .words("-dimensional extension type");
            }
            NoDimension::NoVariableHere => {
                to.words(NO_INTERVAL_VARIABLE);
            }
            NoDimension::VariableOfAnOpenType { waits_on } => {
                to.words("a dimension (`0`, `1` or an interval variable) is expected, but this variable's type is not yet determined (it waits on ")
                    .clause(&**waits_on)
                    .words(") and, whatever that becomes, is a type in some `Type ℓ`, never `𝕀`: a λ binds an interval variable only where `(i : 𝕀) → …` or a path (extension) type is expected");
            }
            NoDimension::VariableOfAnotherType { actual, reason } => {
                to.words("a dimension (`0`, `1` or an interval variable) is expected, but this has type `")
                    .term(actual)
                    .words("`")
                    .clause(reason);
            }
            NoDimension::Number { digit } => {
                to.words("a dimension (an end of the interval or an interval variable) is expected here, and this `")
                    .quoted(digit)
                    .words("` is a number");
            }
            NoDimension::Connection => {
                to.words("a dimension (`0`, `1` or an interval variable) is expected here: the interval has no `∧` or `∨`, which join cofibrations")
                    .advice()
                    .words("for `p (i ∧ j)` write `conn_and p i j` of `std.Path`; build any other square by `hcom`");
            }
            NoDimension::AnotherForm => {
                to.words("a dimension (`0`, `1` or an interval variable) is expected here");
            }
        }
    }
}

/// "`f` declares `{ℓ}` where `g` declares `{ℓ κ}`".
fn declare_other_levels(
    to: &mut Wording,
    (declared, levels): (&NamedItem, &[NamedItem]),
    (first, first_levels): (&NamedItem, &[NamedItem]),
) {
    fn declares(to: &mut Wording, who: &NamedItem, levels: &[NamedItem]) {
        ticked(to, who);
        to.words(" declares `")
            .in_braces(|to| {
                to.list(levels, " ", |to, level| {
                    to.name(level);
                });
            })
            .words("`");
    }
    declares(to, declared, levels);
    to.words(" where ");
    declares(to, first, first_levels);
    if levels == first_levels {
        to.words(" with other bounds");
    }
}

shaped! {
/// Where the nearest records are that do have a field which one record lacks. Either list is empty where antt found none.
pub struct FieldElsewhere {
    /// the last projections of the term, without which it is of such a record
    pub further_out: Vec<NamedItem>,
    /// the projections that lead from the term to such a record
    pub further_in: Vec<NamedItem>,
}
}

/// An opening backtick and the projections by `labels`. The caller closes the quote.
fn projections(to: &mut Wording, labels: &[NamedItem]) {
    for (k, label) in labels.iter().enumerate() {
        to.words(if k == 0 { "`." } else { "." }).name(label);
    }
}

const NO_INTERVAL_VARIABLE: &str = "this name is not an interval variable here (the indices of a constructor's type cannot mention its dimensions: give it fixed indices, and write an `fcoe` along the path in a face)";

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AnnotationAgainstTheDomain {
                expected,
                actual,
                reason,
            } => {
                to.words("this binder is annotated `")
                    .term(actual)
                    .words("` but the function's domain at this binder is `")
                    .term(expected)
                    .words("`")
                    .clause(reason);
            }
            Finding::ChosenByATactic {
                expected,
                actual,
                reason,
            } => {
                to.words("this call has chosen `")
                    .term(actual)
                    .words("` for a blank that the rest of the text makes `")
                    .term(expected)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write the blank's value yourself");
            }
            Finding::BareConstructorAtOtherParameters {
                constructor,
                expected,
                whole,
                unwritten,
                guest,
                reason,
            } => {
                to.words("inside its block, or below its file's `mod … where` line, the bare name `")
                    .name(constructor)
                    .words(match *unwritten {
                        true => "`, for which this text stands,",
                        false => "`",
                    })
                    .words(" builds its type at the parameters that are bound there, and the expected type is `")
                    .term(expected)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words(match guest {
                        true => "write the constructor by a path that the front end lends for it: such a path takes nothing of the block",
                        false => "write the constructor by its whole path",
                    });
                if let Some(whole) = whole {
                    let places = constructor.spelled().matches('◌').count();
                    to.words(if places == 0 {
                        ", `"
                    } else {
                        ", in front of its arguments: `"
                    });
                    to.quoted(whole);
                    (0..places).for_each(|_| _ = to.words(" …"));
                    to.words("`");
                }
            }
            Finding::BinderAnnotatedAsAProof => {
                to.words("a λ never binds the proof of a cofibration (it is introduced silently where the type is `[φ] → A`)")
                    .advice()
                    .words("drop this binder");
            }
            Finding::BinderOfAnInfinitaryFieldIsNoName { .. } => {
                to.words("in a face, an infinitary field's λ binds plain names (no implicit, typed or tuple binders)");
            }
            Finding::CofibrationExpected { a_variable } => {
                to.words(match a_variable {
                    true => "a cofibration is expected here",
                    false => {
                        "a cofibration (`i = 0`, `φ ∨ ψ`, a variable `φ : 𝔽`, …) is expected here"
                    }
                });
                if !a_variable {
                    to.advice().words(
                        "where a file gives `∧` or `∨` another meaning, write `φ Prim.Cof.∧ ψ`",
                    );
                }
            }
            Finding::CofibrationVariableExpected { actual, reason } => {
                to.words("a cofibration is expected, but this has type `")
                    .term(actual)
                    .words("`")
                    .clause(reason);
            }
            Finding::CofibrationVariableOfAnOpenType { waits_on } => {
                to.words("a cofibration is expected, but this variable's type is not yet determined (it waits on ")
                    .clause(&**waits_on)
                    .words(") and, whatever that becomes, is a type in some `Type ℓ`, never `𝔽`: a λ binds a cofibration variable only where `(φ : 𝔽) → …` is expected");
            }
            Finding::ComLandsElsewhere {
                actual,
                expected,
                reason,
            } => {
                to.words("this `com` lands in `")
                    .term(actual)
                    .words("` (its line at the target dimension), but `")
                    .term(expected)
                    .words("` is expected")
                    .clause(reason);
            }
            Finding::ComparisonFailedAfterWaiting {
                pair,
                reason,
                waited,
            } => {
                to.clause(&**pair);
                match pair.said_once(reason) {
                    Some(stand_for) => {
                        to.words(": these universe levels cannot be made equal");
                        super::reason::where_the_levels(to, stand_for);
                    }
                    None => {
                        to.words(": does not hold").clause(reason);
                    }
                }
                to.words(" (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration");
                if let SidesThatWaited::Values { .. } = pair.sides {
                    to.words("; the two sides as the solver recorded them");
                }
                to.words(")").clause(&waited.shown).clause(&waited.holed);
            }
            Finding::ConstructorBuildsAnotherType {
                constructor,
                builds,
                expected,
                reason,
            } => {
                to.words("constructor ");
                ticked(to, constructor);
                to.words(" builds a ");
                ticked(to, builds);
                to.words(", but the expected type is `")
                    .term(expected)
                    .words("`")
                    .clause(reason);
            }
            Finding::ConstructorDoesNotFitTheBinders {
                constructor,
                written,
                left_open,
                bound,
                counts,
                takes,
            } => {
                ticked(to, constructor);
                to.words(" with ")
                    .number(*written as u64)
                    .words(" argument(s) written");
                if *left_open > 0 {
                    to.words(" and ")
                        .number(*left_open as u64)
                        .words(" place(s) left open");
                }
                to.words(" does not fit the expected type, which binds ")
                    .number(bound.0.len() as u64)
                    .words(" argument(s)")
                    .clause(bound)
                    .words(": ");
                ticked(to, constructor);
                to.words(" has ").clause(&**counts);
                to.words(match counts.implicit_left_out {
                    0 => " and",
                    _ => ", and",
                })
                .words(" takes only ")
                .number(*takes as u64)
                .words(" of those arguments here");
            }
            Finding::ConstructorGivenTooFewArguments {
                constructor,
                written,
                counts,
                bound,
            } => {
                ticked(to, constructor);
                to.words(" is given ")
                    .number(*written as u64)
                    .words(" argument(s) but has ")
                    .clause(&**counts);
                // (no binder to name: the expected type is the data type itself)
                if !bound.0.is_empty() {
                    to.words(", and the expected type binds only ")
                        .number(bound.0.len() as u64)
                        .words(" more argument(s)")
                        .clause(bound);
                }
            }
            Finding::ConstructorUsedAsAFunction {
                constructor,
                place,
                wants,
                binds,
                reason,
            } => {
                ticked(to, constructor);
                to.words(match place {
                    FilledByABinder::NextArgument => {
                        " used as a function: its next argument is a `"
                    }
                    FilledByABinder::OpenPlace => {
                        " used as a function: the place the section leaves open takes a `"
                    }
                    FilledByABinder::NextMissingField => {
                        " used as a function: its next missing field takes a `"
                    }
                })
                .term(wants)
                .words("`, but the expected type binds a `")
                .term(binds)
                .words("` at that position")
                .clause(reason);
            }
            Finding::DimensionArgumentInAFaceNotPlain { constructor } => {
                to.words("in this face, ");
                ticked(to, constructor);
                to.words("'s dimension arguments are plain dimension terms (a dimension in scope, `0` or `1`)");
            }
            Finding::DimensionBinderAnnotatedOtherwise => {
                to.words("a binder at an extension (path) type ranges over `𝕀`")
                    .advice()
                    .words("annotate it `𝕀` or drop the annotation");
            }
