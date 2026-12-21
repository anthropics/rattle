// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Parse`: the text is not in antt's grammar. Of this kind too, as they were before they were findings: a syntax that is imported from a module with no plug-in, and three bugs of a plug-in's that
//! the reader and the formatter meet where they ask it about a use of its syntax.

use super::{EndingToken, ImportedSyntax, NamedItem, NotYet, Quoted, Worded, Wording};
use crate::token::Rw;

shaped! {
/// What is found.
pub enum Finding in Parse {
    /// A stretch of antt text inside a plug-in's syntax goes on to the end of the file. The error's place is where it begins.
    AnttTextNeverEnds = "antt-text-never-ends" { until: EndingToken },
    /// A `→` stands after a `do` block that ends a sequence.
    ArrowAfterADoBlock = "arrow-after-a-do-block",
    /// What stands where a keyword's form wants an atomic argument is a projection, a `×`, a Σ binder or a brace group.
    AtomicExpressionWantedHere = "atomic-expression-wanted-here",
    /// A typed binder before the `←` of a `do` block's line has two names or more. The error's place is the second.
    BindOfADoBlockBindsSeveral = "bind-of-a-do-block-binds-several",
    /// More than a binder stands before the `←` of a `do` block's line. The error's place is the `←`.
    BindOfADoBlockMatches = "bind-of-a-do-block-matches",
    /// A block comment is opened and never closed. The error's place is its opener.
    BlockCommentNotClosed = "block-comment-not-closed",
    /// After the word of a syntax that opens with `{` stands `{-` or `{!`, which is one token. The error's place is that token.
    BraceOfASyntaxIsAnotherToken = "brace-of-a-syntax-is-another-token" {
        syntax: Box<ImportedSyntax>,
        /// it is `{-`, a comment's opener; else `{!`, a hole's
        comment: bool,
    },
    /// A brace stands in the list of a `from` line.
    BraceOnAFromLine = "brace-on-a-from-line",
    /// In a stretch of antt text inside a plug-in's syntax, a closer meets an open bracket of another kind. The error's place is that bracket.
    BracketOfAnttTextClosedByAnother = "bracket-of-antt-text-closed-by-another" {
        opener: Quoted,
        closer: Token,
        wanted: Token,
    },
    /// A stretch of antt text inside a plug-in's syntax goes on to the end of the file with a bracket open. The error's place is the innermost.
    BracketOfAnttTextNeverClosed = "bracket-of-antt-text-never-closed" { opener: Quoted, until: EndingToken },
    /// On the line where a declaration or a statement begins, a token stands that cannot go on with it.
    CannotContinue = "cannot-continue" { found: Token, in_a_do_block: bool },
    /// In a stretch of antt text inside a plug-in's syntax, a closer stands with no bracket open.
    CloserOfNothingInAnttText = "closer-of-nothing-in-antt-text" { closer: Token, until: EndingToken },
    /// `[ x, ]` stands where `[ x ]` is a cofibration. The error's place is the comma.
    CommaAfterACofibration = "comma-after-a-cofibration",
    /// A brace group stands after a constructor's name.
    ConstructorDeclaresLevelParameters = "constructor-declares-level-parameters",
    /// `--` stands right after a character after which it begins no comment.
    DashesRightAfterACharacter = "dashes-right-after-a-character" {
        before: Quoted,
        /// which character that is, if it is one that is not drawn
        not_drawn: Option<Box<NotYet>>,
    },
    /// `--` stands right after a dot, where a segment or a field's name is read.
    DashesWantASpace = "dashes-want-a-space",
    /// The word `do` stands where a declaration begins.
    DeclarationBeginsWithDo = "declaration-begins-with-do",
    /// A `do` has no statement after it. The error's place is the `do`.
    DoBlockWithNoStatement = "do-block-with-no-statement",
    /// A dot right after a name has after it neither a segment, nor a space, nor the end of the line.
    DotAfterANameHasNoUse = "dot-after-a-name-has-no-use",
    /// A dot that follows no name has after it neither a name, nor a number, nor a space.
    DotByItselfHasNoUse = "dot-by-itself-has-no-use",
    /// The name `[]` stands where a group in square brackets is wanted.
    EmptyBracketsAreAName = "empty-brackets-are-a-name" { group: BarGroup },
    /// Nothing stands between `«` and `»`.
    EmptyEscape = "empty-escape",
    /// A term stands in a cofibration with no `=` after it.
    EqualsWantedInACofibration = "equals-wanted-in-a-cofibration",
    /// A `»` stands with no `«` before it.
    EscapeCloserWithNoOpener = "escape-closer-with-no-opener",
    /// A `«` has no `»` after it on its line.
    EscapeNotClosed = "escape-not-closed",
    /// An escape begins in the middle of a part of a name. The error's place is the `«`.
    EscapeSetTightAfterAPart = "escape-set-tight-after-a-part",
    /// One thing is wanted by the grammar, and another stands there. The error's place is what stands there.
    ExpectedAndFound = "expected-and-found" {
        expected: Wanted,
        found: Token,
        /// A name is wanted, and what stands there is a reserved word that can be written as a name: the sentence says how.
        as_a_name: Option<Rw>,
    },
    /// A brace group stands after a field's name.
    FieldDeclaresLevelParameters = "field-declares-level-parameters",
    /// The file is too large for antt's places, which count bytes in 31 bits.
    FileTooLarge = "file-too-large",
    /// A character that no text of antt's may hold.
    ForbiddenCharacter = "forbidden-character" { why: Box<NotYet> },
    /// A closer stands where the innermost open group wants another. The error's place is that closer.
    GroupClosedByAnotherCloser = "group-closed-by-another-closer" { closer: Token, found: Token },
    /// A bracket group is open where its block, or the file, ends. The error's place is that end.
    GroupNeverClosed = "group-never-closed" {
        opener: Token,
        opened_at: crate::message::Place,
        reached: Token,
    },
    /// A bracket group's contents end, and what comes next is not its closer. The error's place is what comes next.
    GroupNotClosed = "group-not-closed" {
        closer: Token,
        opener: Token,
        opened_at: crate::message::Place,
        found: Token,
    },
    /// A dot with a brace right after it stands below the file's header, outside the list of an `open`.
    GroupOutsideTheHeader = "group-outside-the-header",
    /// A `use`, `from` or `mod` line stands below a declaration.
    HeaderLineBelowADeclaration = "header-line-below-a-declaration" { line: Rw },
    /// A hole stands in the value that an `open` opens. The error's place is the hole.
    HoleInTheValueOfAnOpen = "hole-in-the-value-of-an-open",
    /// A word holds the mark of an argument place, and places and parts do not alternate in it.
    HoleOfNoOperator = "hole-of-no-operator" { word: Quoted },
    /// A brace group with a `:` stands inside an expression.
    ImplicitBinderInsideAnExpression = "implicit-binder-inside-an-expression",
    /// Instance brackets with a `:` stand inside an expression.
    InstanceBinderInsideAnExpression = "instance-binder-inside-an-expression",
    /// The last statement of a `do` block is a `let` or a bind. The error's place is that statement.
    LastStatementOfADoBlockBinds = "last-statement-of-a-do-block-binds" { then: AfterTheLastStatement },
    /// On a line indented past the block's column stands what cannot go on with the item above. The error's place is the line's first token.
    LineReadAsAContinuation = "line-read-as-a-continuation" {
        /// what cannot go on with it
        found: Token,
        in_a_do_block: bool,
    },
    /// A pair of braces in the list of an `open` is empty.
    ListOfAnOpenIsEmpty = "list-of-an-open-is-empty",
    /// `axiom` stands beside a mark that speaks of a definition's body.
    MarkOfABodyOnAnAxiom = "mark-of-a-body-on-an-axiom" {
        /// the mark that speaks of a body
        mark: Rw,
    },
    /// One mark stands twice before a declaration. The error's place is the second.
    MarkWrittenTwice = "mark-written-twice" { mark: Rw },
    /// Marks stand before something that does not take them.
    MarksBeforeWhatTakesNone = "marks-before-what-takes-none" {
        /// the last of the marks
        last: Rw,
        before: MarksBefore,
        found: Token,
    },
    /// The marks before a signature's name stand in another order than `unfoldable abbrev pub`, or `axiom pub`.
    MarksOutOfOrder = "marks-out-of-order",
    /// What `instance` and the marks after it stand before is no signature. The error's place is the first of those marks.
    InstanceBeforeNoSignature = "instance-before-no-signature",
    /// A `mutual` has no declaration after it. The error's place is the word.
    MutualBlockWithNoDeclaration = "mutual-block-with-no-declaration",
    /// The header has a second line for the file's parameters. The error's place is that line's first word.
    SecondModuleLine = "second-module-line",
    /// A line that begins `module` is neither the header's line for the file's parameters nor a block with no name. The error's place is the token that shows it.
    ModuleLineOfAnotherForm = "module-line-of-another-form",
    /// Levels or terms stand on a `use` line in no form that applies a module. The error's place is the first token that does not fit.
    ModuleAppliedInAnotherForm = "module-applied-in-another-form",
    /// A bare `*` stands among other names in a list that has no braces, or on a `from` line that applies its module.
    StarBesideMore = "star-beside-more",
    /// A file has a line that gives a module `..`, and also something other than `mod` and `use` lines, or a `use` line that gives terms or names a level. The error's place is the `..`.
    TwoDotsBesideMore = "two-dots-beside-more",
    /// A `use` line in a named block brings syntax, or has a glob or `..`. The error's place is its `use`.
    NoLineForANamedBlock = "no-line-for-a-named-block",
    /// Nothing is indented below the first line of a named block. The error's place is its `mod`.
    NamedBlockWithNoDeclaration = "named-block-with-no-declaration",
    /// Braces on the first line of a named block hold several names and no type. The error's place is the brace.
    NamesOfAReopeningInOneBrace = "names-of-a-reopening-in-one-brace",
    /// `pub` stands before a `mod … where` line of the header below which nothing is indented. The error's place is its `mod`.
    PubOnTheFilesLine = "pub-on-the-files-line",
    /// A named block has a dotted name. The error's place is the name.
    NamedBlockWithADottedName = "named-block-with-a-dotted-name",
    /// The first line of a named block ends in a brace, and does not parse. The error's place is the brace.
    NamedBlockInBraces = "named-block-in-braces",
    /// A `=` follows `mod` and a name. The error's place is the `=`.
    ModWithAnEqualsSign = "mod-with-an-equals-sign",
    /// Below the header, no name follows `mod`. The error's place is what follows.
    NamedBlockWithNoName = "named-block-with-no-name",
    /// A `use` line begins at a named block that the file has further down. The error's place is its `use`.
    UseAboveItsBlock = "use-above-its-block" { line: u64 },
    /// An `open` line begins at a named block, and has no list. The error's place is its `open`.
    OpenOfANamedBlock = "open-of-a-named-block",
    /// A hole stands among the terms that a `use` line gives to a module.
    HoleGivenToAModule = "hole-given-to-a-module",
    /// A name with a segment that antt made, which begins with `@`. The error's place is the first such `@`.
    NameThatAnttMade = "name-that-antt-made" { of: MadeFor },
    /// A name with a mark, `x@1`, which antt prints for a name behind a nearer one of its spelling.
    NameWithAMark = "name-with-a-mark",
    /// A name with the mark `@0`, which antt prints and the surface language cannot spell.
    NameWithTheMarkZero = "name-with-the-mark-zero",
    /// A form that reaches as far right as it can stands as an argument that is not the last.
    NeedsParenthesesHere = "needs-parentheses-here" { found: Token },
    /// A declaration begins with a name, and is neither a signature nor a clause. The error's place is where it begins.
    NeitherSignatureNorDefinition = "neither-signature-nor-definition" {
        /// the declaration's first token
        begins: Quoted,
        /// where the look for a `=` ended
        before: Token,
    },
    /// The file's header imports a syntax from a module for which no plug-in is registered, so that nobody can say where a use of it ends, or lay one out. The error's place is the module's
    /// name on the line.
    NoPlugInForAnImportedSyntax = "no-plug-in-for-an-imported-syntax" {
        syntax: Box<ImportedSyntax>,
        /// the sentence, which says that the module cannot be had and why
        refused: Box<crate::message::ImportRefused>,
    },
    /// A word that opens another kind of declaration stands in a `where` block.
    NotInAWhereBlock = "not-in-a-where-block" { word: Rw },
    /// A character that no name may hold stands between `«` and `»`. The error's place is the character.
    NotInAnEscapedName = "not-in-an-escaped-name" { character: Quoted },
    /// A run of characters is taken for a numeral and is not well formed.
    NumeralIllFormed = "numeral-ill-formed" { why: Box<NotYet> },
    /// A numeral is too large for what it is read as. The error's place is the numeral.
    NumeralTooLargeFor = "numeral-too-large-for" { numeral: Token, read_as: NumeralReadAs },
    /// A numeral, a dot and a numeral, set tight. The error's place is the dot.
    NumeralWithAFraction = "numeral-with-a-fraction",
    /// An `open` line of a record's body does not stand directly under the field that it names. The error's place is that name.
    OpenNotUnderItsField = "open-not-under-its-field",
    /// Two syntax imports of one header begin alike: by one word, or by one opener with no word. The error's place is the second.
    OpenerOfTwoSyntaxes = "opener-of-two-syntaxes" {
        second: Box<ImportedSyntax>,
        earlier: Box<ImportedSyntax>,
        /// where the earlier one stands, if it stands in this text
        earlier_at: Option<crate::message::Place>,
    },
    /// `«deriving»`, which no escape makes a name of.
    OwnSegmentEscaped = "own-segment-escaped" { text: Quoted },
    /// `use package.package`.
    PackageAfterUsePackage = "package-after-use-package",
    /// In a file's header `package.` stands elsewhere than right behind `use`.
    PackageElsewhereInAHeader = "package-elsewhere-in-a-header",
    /// Something goes on right after the `»` of an escape. The error's place is what goes on.
    PartSetTightAfterAnEscape = "part-set-tight-after-an-escape",
    /// Something other than a bar or the closer stands after a part of a group in square brackets.
    PartsAreSetApartByBars = "parts-are-set-apart-by-bars" { group: BarGroup, found: Token },
    /// A BUG IN A PLUG-IN, and none in the text. The body that a plug-in gave for a use of its syntax, where the formatter asked it to lay the use out, would not be read back as one body.
    /// The error's place is the whole use.
    PlugInFormatsABodyThatIsNotReadBack = "plug-in-formats-a-body-that-is-not-read-back" {
        syntax: Box<ImportedSyntax>,
        /// the plug-in, as it describes itself
        plugin: Box<NamedItem>,
        why: NotReadBack,
    },
    /// A BUG IN A PLUG-IN, and none in the text. Asked to lay a use of its syntax out, a plug-in refused it at a place that is none in the text. The error's place is the whole use.
    PlugInRefusesToFormatAtNoPlace = "plug-in-refuses-to-format-at-no-place" {
        syntax: Box<ImportedSyntax>,
        /// the plug-in, as it describes itself
        plugin: Box<NamedItem>,
        /// the bytes at which it refused: the first, and the one behind the last
        start: u32,
        end: u32,
        /// what it said
        saying: Box<NotYet>,
    },
    /// A BUG IN A PLUG-IN, and none in the text. Asked where a use of its syntax ends, a plug-in gave an answer that cannot be one. The error's place is the use's opener.
    PlugInSaysWronglyWhereAUseEnds = "plug-in-says-wrongly-where-a-use-ends" {
        syntax: Box<ImportedSyntax>,
        /// the plug-in, as it describes itself
        plugin: Box<NamedItem>,
        fault: FaultOfAnExtent,
    },
    /// A dot and a name stand after a space, or after something that is no name, no term in parentheses and no use of a plug-in's syntax.
    ProjectionTouchesNoTerm = "projection-touches-no-term",
    /// A dot and a name stand after a λ's binders: the binder's dot has no space after it.
    ProjectionWhereBindersEnd = "projection-where-binders-end",
    /// A qualified name stands among a λ's binders: the binder's dot has no space after it.
    QualifiedNameWhereBindersEnd = "qualified-name-where-binders-end" { text: Quoted },
    /// What stands in an escape begins with `?`.
    QuestionMarkEscaped = "question-mark-escaped",
    /// A quoted text cannot be read. The error's place is where in it.
    QuotedTextIllFormed = "quoted-text-ill-formed" { why: Box<NotYet> },
    /// A λ's binder is `record { … }` with a `:` in a field. The error's place is that sign.
    RecordTypeWhereAPatternIsWanted = "record-type-where-a-pattern-is-wanted",
    /// `..` stands neither last in a record's pattern nor behind the path of a `use` line.
    RestOutOfPlace = "rest-out-of-place",
    /// A reserved word stands where a binder's name does.
    ReservedWordAsABinder = "reserved-word-as-a-binder" { word: Rw },
    /// A reserved word stands where a signature's name does.
    ReservedWordDeclared = "reserved-word-declared" { word: Rw },
    /// A reserved word that begins a form is followed by fewer arguments than the form takes. The error's place is the word.
    ReservedWordShortOfArguments = "reserved-word-short-of-arguments" { word: Rw },
    /// In a `do` block a `;` stands beside a line's end, which parts two statements by itself.
    SemicolonBesideANewLine = "semicolon-beside-a-new-line",
    /// In a `do` block a `;` has no statement on one side.
    SemicolonWithNoStatement = "semicolon-with-no-statement" {
        /// on which side: after it, or before it
        after: bool,
    },
    /// What stands before a signature's colon is no plain name.
    SignatureOfNoPlainName = "signature-of-no-plain-name" { found: Token },
    /// A space stands between a path, its dot and the group.
    SpaceRoundTheDotOfAGroup = "space-round-the-dot-of-a-group",
    /// A `×` stands after the binders of a function type.
    TimesContinuesAPiTelescope = "times-continues-a-pi-telescope",
    /// The tubes of a composition stand where its cap is wanted.
    TubesBeforeTheCap = "tubes-before-the-cap" {
        /// `hcom` or `com`
        former: Rw,
    },
    /// A tuple pattern has one component. The error's place is its opener.
    TupleOfOneComponent = "tuple-of-one-component",
    /// `«_»`.
    UnderscoreEscaped = "underscore-escaped",
    /// A character that begins no token. (In a text it is always `@`: every other character is a name's, a delimiter with an arm of its own, white space, or forbidden.)
    UnexpectedCharacter = "unexpected-character" { character: Quoted },
    /// Several names follow `unfolding K =` with no parentheses around them.
    BundleWithoutParentheses = "bundle-without-parentheses",
    /// Something that is no name stands on an `unfolding` line, after its names.
    UnfoldingTakesOnlyNames = "unfolding-takes-only-names" { found: Token },
    /// A use of an imported syntax is opened and never closed. The error's place is the opener.
    UseOfASyntaxNotClosed = "use-of-a-syntax-not-closed" {
        syntax: Box<ImportedSyntax>,
        counted: DelimitersCounted,
    },
    /// A clause's `where` has no declaration after it. The error's place is the `where`.
    WhereBlockWithNoDeclaration = "where-block-with-no-declaration",
    /// The word of an imported syntax stands with no opener after it on its line.
    WordOfASyntaxWithNoOpener = "word-of-a-syntax-with-no-opener" { syntax: Box<ImportedSyntax> },
    /// What stands after the marker `syntax` on a `use` line has not the shape of a name of syntax. (Of a line that a host gives as data the scope checker finds the same:
    /// `scope::Finding::CannotNameSyntax`.)
    WrittenNameCannotNameSyntax = "written-name-cannot-name-syntax" { local: Quoted },
}
}

shaped! {
/// How the delimiters of an imported syntax were counted to find where a use ends.
pub enum DelimitersCounted {
    /// each wherever it stands, in a string or a comment of either language too
    WhereverTheyStand,
    /// each but those in a comment of antt's and in a quoted text of antt's
    OutsideCommentsAndQuotedTexts,
}
}

shaped! {
/// Why a body that a plug-in gave to the formatter would not be read back as one body.
pub enum NotReadBack {
    /// the syntax opens with `{`, and with the body's first character, `-` or `!`, that makes one token of antt's
    BeginsATokenWithTheBrace { first: Quoted },
    /// it holds a character that no text of antt's may hold
    HoldsAForbiddenCharacter {
        /// the character's number in Unicode
        code_point: u32,
    },
    /// read again, it ends at a closer inside it
    EndsEarly {
        /// so many of its bytes stand before that closer
        after: usize,
        /// so many bytes it has
        of: usize,
    },
    /// read again, it is refused
    Refused {
        /// what is said of it
        saying: Box<NotYet>,
    },
}
}

shaped! {
/// What is wrong with a plug-in's answer on where a use of its syntax ends.
pub enum FaultOfAnExtent {
    /// before it answered, it asked antt to read antt text from a byte that is no place in the body
    AskedToReadFromNoPlace { byte: usize },
    /// the byte that it gave is no place in the text behind the opener
    AnsweredNoPlace { byte: usize },
    /// at the byte that it gave the closer does not stand
    AnsweredWhereNoCloserStands { byte: usize },
    /// it refused the use at a place that is none in the text at or behind the opener
    RefusedAtNoPlace {
        /// the bytes at which it refused: the first, and the one behind the last
        start: u32,
        end: u32,
        /// what it said
        saying: Box<NotYet>,
    },
}
}

shaped! {
/// What the grammar wants at a place.
pub enum Wanted {
    /// a binder, or the word that ends the binders
    ABinderOr { stop: Rw },
    /// a block
    ABlock,
    /// a brace group after a function: an implicit argument by name, or level arguments
    ABraceGroupOfArguments,
    /// a cofibration
    ACofibration,
    /// a constructor's name
    AConstructorName,
    /// a declaration
    ADeclaration,
    /// a dimension
    ADimension,
    /// a field's name
    AFieldName,
    /// a field's name in the list of an `open`
    AFieldOfTheRecord,
    /// a binder of a λ
    ALambdaBinder,
    /// a binder of a λ, before the `←` of a `do` block's line
    ALambdaBinderBeforeABind,
    /// a binder of a λ, or the dot that ends the binders
    ALambdaBinderOrTheDot,
    /// a line, `(i. A)`
    ALine,
    /// a motive, after the `as` of an `elim`
    AMotiveAfterAs,
    /// a numeral, after the `+` of a level
    ANumeralAfterPlusInALevel,
    /// a path of names
    APath,
    /// the precedence of a fixity line
    APrecedenceLevel,
    /// a term, where one is read by itself
    ATerm,
    /// a universe level
    AUniverseLevel,
    /// an expression that needs no brackets
    AnAtomicExpression,
    /// an expression
    AnExpression,
    /// the `→` after binders at the start of an expression
    ArrowAfterTheBinders,
    /// the dimension that `∀` binds
    BoundDimension,
    /// the brace after the word `record`
    BraceOfARecord,
    /// the bracket that begins a group of parts set apart by bars
    BracketBeginning { group: BarGroup },
    /// the dimension that a line binds
    DimensionBinderOfALine,
    /// the dimension that a tube binds
    DimensionBinderOfATube,
    /// the dot after the dimension that `∀` binds
    DotAfterTheBoundDimension,
    /// the dot after the dimension that a line binds
    DotAfterTheDimensionBinder,
    /// the end of the file
    EndOfFile,
    /// the end of a term that is read by itself
    EndOfTheTerm,
    /// the end of the tree of a `use` line that is read by itself, where the text goes on
    EndOfTheUseLine,
    /// the word that begins an import line which is read by itself
    FirstWordOfAnImportLine,
    /// the names of level parameters
    LevelParameterNames,
    /// the name of a `mod` line
    NameOfAChildModule,
    /// the name after the word `data`
    NameOfADataType,
    /// the name after the word `record` of a declaration
    NameOfARecord,
    /// the name of a `ruleset`
    NameOfASet,
    /// a name in instance brackets
    NameInInstanceBrackets,
    /// the name in a λ's braces
    NameOfAnImplicit,
    /// the name in the braces of an argument
    NameOfAnImplicitArgument,
    /// the name after `let instance`
    NameAfterLetInstance,
    /// the name after the `=` in a λ's braces
    NameToBind,
    /// behind a field's label and `as`: the name by which the later fields mention the field
    BinderOfAField,
    /// the name after the `as` of a `use` line
    NameToBringItInAs,
    /// the name after the `as` in the list of an `open`
    NameToOpenItAs,
    /// the names in the braces of a binder
    NamesOfAnImplicitBinder,
    /// the names after `unfolding` or `unfold`
    NamesOfTheDefinitionsToUnfold,
    /// the operators of a fixity line
    OperatorNamesOfAFixity,
    /// the start of the file
    StartOfTheFile,
    /// `use` and its brace, behind the value of an `open`
    TheListOfAnOpen,
    /// the `×` after a binder in the middle of an expression
    TimesAfterTheSigmaBinder,
    /// what follows the field's name on an `open` line of a record's body
    WhatAnOpenedFieldBrings,
    /// what a `let` binds
    WhatALetBinds,
    /// one reserved word or sign
    Word { word: Rw },
}
}

shaped! {
/// A token, as a sentence of the reader's names it.
pub enum Token {
    /// the end of a block
    BlockEnd,
    /// the start of a block
    BlockStart,
    /// a comma
    Comma,
    /// the binder dot
    Dot,
    /// the end of the file; or ends of blocks with nothing after them
    EndOfFile,
    /// the end of a term that is read by itself, where the text goes on
    EndOfTheTerm,
    /// a hole, with a name or without
    Hole { text: Quoted },
    /// the closer of a hole with contents
    HoleClose,
    /// the opener of a hole with contents
    HoleOpen,
    /// a left brace
    LeftBrace,
    /// the opener of instance brackets
    LeftInstanceBracket,
    /// a left parenthesis
    LeftParenthesis,
    /// a name
    Name { text: Quoted },
    /// a line at the block's indentation
    NewDeclaration,
    /// a numeral
    Numeral { text: Quoted },
    /// a projection, by name or by number
    Projection { text: Quoted },
    /// a name of two or more segments
    QualifiedName { text: Quoted },
    /// a quoted text, with its quotes
    QuotedText { text: Quoted },
    /// a right brace
    RightBrace,
    /// the closer of instance brackets
    RightInstanceBracket,
    /// a right parenthesis
    RightParenthesis,
    /// a semicolon
    Semicolon,
    /// what stands between the delimiters of an imported syntax
    SyntaxBody,
    /// the opener or the closer of an imported syntax
    SyntaxDelimiter { text: Quoted },
    /// a reserved word or sign, in antt's own spelling
    Word { word: Rw },
}
}

shaped! {
/// A group in square brackets whose parts are set apart by bars.
pub enum BarGroup {
    /// the faces of a system
    ASystem,
    /// the cases of an `elim`
    TheCases,
    /// the tubes of a composition
    TheTubes,
}
}

shaped! {
/// What comes after the last statement of a `do` block.
pub enum AfterTheLastStatement {
    /// something else, and a line behind a `do` block inside the statement was read as part of the statement
    ALineThatWentOn,
    /// an `in` at the statements' column, which has ended the block, and the statement is a `let`
    AnInOnTheNextLine,
    /// something of which the sentence says nothing
    SomethingElse,
    /// on the same line, a `;`, which is a record's and has ended the block
    TheSemicolonOfARecord,
}
}

shaped! {
/// What antt made a segment of a name for.
pub enum MadeFor {
    /// `f.@where.g`
    AFunctionOfAWhereBlock,
    /// `f.@unfolding`
    ABody,
    /// `f.@abbrev`
    AnAbbrevOfABlock,
    /// `x.@unfold-1`
    AnUnfoldIn,
    /// `f.@3`, or another of which the sentence says no more
    SomethingElse,
}
}

shaped! {
/// What marks stand before, that does not take them.
pub enum MarksBefore {
    /// an `unfolding` line
    AnUnfoldingLine,
    /// `axiom` is among them, and no signature follows
    AxiomBeforeNoSignature,
    /// a mark that speaks of a body stands before a declaration that has none
    MarkOfABodyBeforeNoDefinition,
    /// nothing that a declaration begins with
    NoDeclaration,
    /// `pub` is among them, and a `mutual` or a `mod _` block follows
    PubBeforeABlock,
}
}

shaped! {
/// A note that the parser puts after what it has found, in brackets: a likely cause, or antt's way of what the text may have meant. (An entry of the message's additions:
/// [`crate::matter::Added::NotedByTheParser`].)
pub enum Note {
    /// how the reserved word at the error's place is written as a name
    IfMeantAsAName { word: Rw },
    /// a name at or before the error has a part that is no name
    PartIsNoName {
        at: crate::message::Place,
        name: Quoted,
    },
    /// a name near the error looks like a square bracket set tight against what it holds
    ReadAsOneName { name: Quoted },
    /// the same, as the layout pass says it, which does not say that `[` and `]` are characters of names
    ReadAsOneNameInShort { name: Quoted },
    /// the `;` before the record's field that is refused has ended a `do` block
    SemicolonEndedADoBlock { at: crate::message::Place },
    /// what the text may have been meant for, by its form
    SlipOfForm { slip: Slip },
    /// a sign of antt's own stands where it cannot: what it may have been meant for
    StraySign { sign: Quoted },
    /// something at or before the error is written as in another language: antt's way of it
    WrittenSoElsewhere { written: Quoted },
}
}

shaped! {
/// A slip of form, that no single spelling shows. The lexer, the parser or the scope checker knows it where it refuses the text, and asks for its hint there by name
/// (`crate::habits::of_a_slip`).
pub enum Slip {
    /// `n@(suc m)` in a pattern (the lexer says it of every `@` but a mark's, `x@1`: it cannot tell a pattern from a term)
    AsPattern,
    /// `record { x as y = e }`
    AsInARecordsValue,
    /// `record { p.x = e }`
    DottedLabelInALiteral,
    /// `(e : A)` right of a `=`
    Ascription,
    /// `f (x : A) : B`, `f (x : A) = e`
    BindersBeforeTheColon,
    /// `λ { p → a ; q → b }`, `λ where`; `λ {x y}. e`, `λ {x : A}. e`
    BracesAfterALambda,
    /// `elim f x [ … ]`
    CallAfterElim,
    /// `hcom 0 1 f x [ … ]`
    CallAsACap,
    /// `record { f: A }`, `f: A`, `let x: A = e`, `{x: A} → B`, `λ (x: A). e`
    ColonSetTight,
    /// `C[◌,◌] : A`
    CommaInAName,
    /// `record { f = a, g = b }`, `record { f : A, g : B }`, or nothing between the fields
    CommaInARecord,
    /// `p .f = e`, `f .n x = e`
    Copattern,
    /// `data T = A | B`, `data T where`
    DataWithNoType,
    /// `s.len()`, `f()`
    EmptyParenthesesAfterAName,
    /// `⌜ (x : A) → B ⌝`
    FunctionTypeInTheMiddle,
    /// `let x = a in` before the next statement of a `do` block
    InEndsAStatement,
    /// `λ ⦃x y⦄. e`, `λ ⦃x : A⦄. e`
    InstanceBracketsAfterALambda,
    /// a block under `instance`, `instance m : T where`, a field `instance f : A`
    InstanceOfAnotherForm,
    /// `| p = e`, `| c : T`
    LeadingBar,
    /// `let f x = e`
    LetOfAFunction,
    /// `let x = a`, and then a second binding or a type, where `in` is wanted
    LetOfTwo,
    /// `let x = a` at the end of a clause
    LetWithNoIn,
    /// `from M use 0`, `3 : A`, `λ 0. e`, `(0 : A) → B`
    BareNumber,
    /// `elim e [ p | q ↦ a ]`, `f (p | q) = a`
    OrPattern,
    /// `record { ‹private a.R.f› = e }`
    PastedMark,
    /// `(a +)`, `(+ a)`
    Section,
    /// `r { f = a; g = b }`, `f {x = a, y = b}`
    SeveralInABrace,
    /// `x y : A` or `x, y : A`, as fields or as a signature
    SeveralNamesBeforeAColon,
    /// `{{x : A}} → B`, `f {{x = e}}`
    TwoBraces,
    /// `f {suc n} = e`, `f {g x}`, `f {A x} = e`
    UnnamedInBraces,
    /// `⦃C A⦄ → B`, `f ⦃g x⦄`
    UnnamedInInstanceBrackets,
}
}

impl Copy for Slip {}

shaped! {
/// What a numeral is read as that must fit in 32 bits.
pub enum NumeralReadAs {
    /// the precedence of a fixity line
    APrecedenceLevel,
    /// the number of a positional field
    AProjection,
    /// a universe level, or what is added to one
    AUniverseLevel,
}
}

const A_LAMBDA_BINDER: &str = "a λ binder — `x`, `_`, `{x}`, `{x = y}`, `⦃x⦄`, `⦃x = y⦄`, `(x : A)`, a tuple pattern `(x , y)`, a record's pattern `record { f = x }`, or either with its type, `((x , y) : A)`";

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AnttTextNeverEnds { until } => {
                to.words("the antt text that begins here never ends: it should end at a `")
                    .ending_token(until)
                    .words("` that is a token by itself, outside every bracket, and none follows");
            }
            Finding::ArrowAfterADoBlock => {
                to.words("`→` cannot follow a `do` block that ends a sequence: parenthesize the block, or all that stands before the `→`");
            }
            Finding::AtomicExpressionWantedHere => {
                to.words("expected an atomic expression here; parenthesize it");
            }
            Finding::BindOfADoBlockBindsSeveral => {
                to.words("`←` binds one name: `(x : A) ← e`");
            }
            Finding::BindOfADoBlockMatches => {
                to.words("in a statement of a `do` block `←` has one thing before it, ")
                    .words(A_LAMBDA_BINDER)
                    .words(
                        ": no constructor is matched there (bind a name and match it with `elim`)",
                    );
            }
            Finding::BlockCommentNotClosed => {
                to.words("unterminated block comment `{-`");
            }
            Finding::BraceOfASyntaxIsAnotherToken { syntax, comment } => {
                to.words(match comment {
                    true => "`{-` is one token, which opens a comment, so `",
                    false => "`{!` is one token, which opens a hole, so `",
                });
                to.of_syntax(syntax, word_of)
                    .words(" {◌}` finds no `{` here: to begin its body with `")
                    .words(match comment {
                        true => "-",
                        false => "!",
                    })
                    .words("`, write `")
                    .of_syntax(syntax, word_of)
                    .words(match comment {
                        true => " { -`; if a comment is meant, put it after the closing brace",
                        false => " { !`",
                    });
            }
            Finding::BracketOfAnttTextClosedByAnother {
                opener,
                closer,
                wanted,
            } => {
                to.words("this `")
                    .quoted(opener)
                    .words("` is not closed: a ")
                    .clause(closer)
                    .words(" stands where its ")
                    .clause(wanted)
                    .words(" should");
            }
            Finding::BracketOfAnttTextNeverClosed { opener, until } => {
                to.words("this `")
                    .quoted(opener)
                    .words("` is never closed: the antt text that it stands in should end at a `")
                    .ending_token(until)
                    .words("` that is a token by itself, outside every bracket");
            }
            Finding::CannotContinue {
                found,
                in_a_do_block,
            } => {
                to.clause(found).words(" cannot continue the ");
                item_of(to, *in_a_do_block).words(" here");
                why_it_cannot_go_on(to, found, *in_a_do_block);
            }
            Finding::CloserOfNothingInAnttText { closer, until } => {
                to.words("this ")
                    .clause(closer)
                    .words(" closes nothing: the antt text that it stands in should end at a `")
                    .ending_token(until)
                    .words("` that is a token by itself, outside every bracket");
            }
            Finding::CommaAfterACofibration => {
                to.words("in this place `[ x ]` is a cofibration, which takes no comma; for a list write `([ x ])`");
            }
            Finding::ConstructorDeclaresLevelParameters => {
                to.words("a constructor declares no level parameters of its own: it takes the data type's (`data X {ℓ} … where`), so its line is `c : T`");
            }
            Finding::DashesRightAfterACharacter { before, not_drawn } => {
                to.words("`--` right after ");
                match not_drawn {
                    None => to.words("`").quoted(before).words("`"),
                    Some(what) => to
                        .words("a character that no text of antt's may hold (")
                        .not_yet(what)
                        .words(")"),
                };
                to.words(" is not a comment, and no name begins with `--`: put a space before it to make it a comment");
            }
            Finding::DashesWantASpace => {
                to.words("`--` begins a comment; put a space before it");
            }
            Finding::DeclarationBeginsWithDo => {
                to.words("no declaration begins with `do`: ");
                if_meant_as_a_name(to, Rw::Do);
            }
            Finding::DoBlockWithNoStatement => {
