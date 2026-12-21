// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Scope`: what the scope checker finds. So far: most of what it finds at one leaf of a `use` line
//! (`Scoper::import_item`); a dotted name of a term that leads into a module which has no such name; a dotted name that is all a module's path, that a module bars, before whose last dot nothing is in scope, or whose first name a declaration hides; a field that the file may not name; a name that is a row of the module's table already, whoever wants it again; and much of what it refuses of a declaration, a
//! block, a fixity line, a pattern, a binder, a level, a dimension, a `do` block, a tactic's option, an `open` line or a name after `unfolding`, where the refusal leans on no path; a dotted name after `unfolding` or `unfold` that leads to what the file may not see, to what is no definition, or that is written like a member; and a name that nothing binds ([`NotInScope`]). And what the session finds, of this kind:
//! a `mutual` block of `data` declarations and definitions; a mark `unfoldable` on what unfolds already; and what stops a module before its text is read, in place of a text
//! that there is not, or where its plug-in's tactics are entered after it. And all that the operator parser finds (`fixity.rs`), at the end; and, behind that, a name that a front end is refused
//! (`names.rs`), whose reasons are an enum of their own ([`super::names::WhyNoName`]), what antt finds of a plug-in's own call (`plugin.rs`), and a level parameter that is named by a sign of levels.
//!
//! STILL IN WORDS ALONE elsewhere: most of what else is said of a path, what is made of another file's words (`token::bad_part_message`, `habits::way`), and `not_checked_for`, which takes a piece of its sentence from its callers. So are
//! those of `seq_item` and `pat_paren`, of what is inlined into them (`tuple_pat_component`, `case`), of `pat_of_expr`, and "this is not a pattern: …" wherever it is said: a finding made in the first
//! four, in any of the ways that were tried, moved a frame that is paid once for each level of a nest (docs/elaborator/messages-as-data.md, section 6), and "this is not a pattern: …" is not to come both with and without matter. `open` also
//! rewords a refusal of a name that is declared already, "… ; open the field `as` another name", and that message has no matter.
//!
//! STILL IN WORDS ALONE at a leaf: a new name that
//! cannot be one (`check_usable_word`). And whatever is found of the line before its leaves are read (`import_line`,
//! `words_of_a_leaf`, `use_decl`): among it "`M` is a module: only a definition has a body to unfold …" of a path that is a module's whole path, which has the words of
//! [`Finding::UnfoldableModule`] and no matter.

use super::matches::Of;
use super::names::WhyNoName;
use super::{
    HeldMessage, NamePart, NamedItem, NamedModule, NotYet, Quoted, ShownTerm, Worded, Wording,
};
use crate::message::{Notion, Place};
use crate::span::Span;

shaped! {
/// Why a definition at the head of a pattern is none.
pub enum NoPattern {
    /// the pattern gives it other arguments than its explicit ones, which are so many
    Takes { arguments: u32 },
    /// its call comes to this, which is no constructor or tuple, nor beneath one an argument
    Stops { at: ShownTerm },
    /// its call comes to this literal of a native extension, or holds it
    StopsAtALiteral { at: ShownTerm },
    /// an argument stands in it again, and matching does not force that: written out, it matches this
    Twice { matched: ShownTerm },
    /// the explicit argument of this number, from 1, stands nowhere in it, or in implicit places alone
    Leaves { argument: u32 },
    /// written out, it matches this, which is no call of it
    MatchesMore { matched: ShownTerm },
    /// it heads a case of `elim`, and comes to a tuple
    NoConstructorForACase,
    /// antt cannot read the type at which it stands
    CannotBeHeld,
    /// it stands at another type than it ends in
    OfAnotherType { its: ShownTerm, matched: ShownTerm },
    /// it is abstract, or a member of a `mutual` block
    NoAbbrevByItself,
}
}

shaped! {
/// What is found.
pub enum Finding in Scope {
    /// A `use` line, or an import line that a host states as data, is refused for its module, and `refused` says which line, where it stands, and why. The kinds of reason are that datum's own
    /// (`why` in the report), so they have no codes here. WHOEVER MAKES A MESSAGE OF A `message::ImportRefused` ALONE GETS THIS FINDING, a plug-in and a host too
    /// (`impl From<ImportRefused> for Message`); `ElabError::reclassed` is true of an error of another kind that holds such a message. `by_a_glob`: only a glob brings the path's first name, and
    /// the sentence goes on with how the path is to begin.
    ImportRefused = "import-refused" {
        refused: Box<crate::message::ImportRefused>,
        by_a_glob: Option<Box<BroughtByAGlobAlone>>,
    },
    /// A dotted name of a term or of a pattern, `before.last`, and nothing that has members is named `before`: no module, record or data type. The error's place is the name.
    NothingBeforeTheDotIsInScope = "nothing-before-the-dot-is-in-scope" { what: Box<NothingBeforeTheDot> },
    /// A dotted name of a term or of a pattern is the whole path of a module that a `use` line names, and then more; but its first name is a record or a data type of the file's own here, which
    /// hides the library of that name, so that the path is not read as one. The error's place is the name.
    DeclarationHidesALibrary = "declaration-hides-a-library" { what: Box<HidesALibrary> },
    /// A dotted name of the text leads to or through a module that the file cannot have. `name`: the dotted name, as the sentence states it. `bars`: the module, by its whole name, and why: the kinds of
    /// reason are that datum's own (`why` in the report), so they have no codes here.
    ModuleBarsAPath = "module-bars-a-path" {
        name: NamedItem,
        bars: Box<crate::message::NotHad>,
    },
    /// A `use` line marked `pub` names a row of `leaf.stood_in`'s table that is not `pub`. `module`: the module that the row denotes, if it denotes one.
    PrivateIsNotPassedOn = "pub-use-of-what-is-private" {
        leaf: Box<Leaf>,
        module: Option<NamedModule>,
        /// `leaf.stood_in` is a named block
        a_block: bool,
    },
    /// A line `unfoldable use a.b` ends at a module, and the table has a definition of the same spelling, whose body the line `write` would pass on.
    UnfoldableModuleBesideAnItem = "unfoldable-use-of-a-module-that-shares-its-name" {
        leaf: Box<Leaf>,
        module: NamedModule,
        write: Box<crate::message::Import>,
    },
    /// A `use` line marked `unfoldable` brings a module, which has no body.
    UnfoldableModule = "unfoldable-use-of-a-module" {
        leaf: Box<Leaf>,
        module: NamedModule,
    },
    /// The line asks for a name, and the module exports syntax of that spelling and no name.
    SyntaxAsAName = "syntax-brought-in-as-a-name" { leaf: Box<Leaf> },
    /// The module has no such name that the importer can name. `refused`: the sentence's first part, which says so. `glob`: the name is `*`, on a `use` line and not on a line that
    /// came with a host's term, and this is the module as a glob's line would write it.
    NoSuchName = "module-has-no-such-name" {
        leaf: Box<Leaf>,
        refused: Box<crate::message::ImportRefused>,
        hint: Option<Box<Hint>>,
        glob: Option<Box<NamedModule>>,
    },
    /// A dotted name in a term leads into the module `stood_in`, which has no `name` that can be named from where the term stands. `written`: the whole dotted name.
    /// `stood_in` is spelled by the path that led to it.
    NoSuchNameBehindAModule = "module-has-no-such-name-for-a-term" {
        written: NamedItem,
        name: NamedItem,
        stood_in: Box<NamedModule>,
        hint: Option<Box<Hint>>,
    },
    /// A dotted name leads to the item `of`, which has no `member`. `written`: the whole dotted name.
    NoSuchMember = "no-such-member" {
        written: NamedItem,
        of: Box<NamedItem>,
        of_is: OwnerOfMembers,
        member: Box<NamedItem>,
    },
    /// A dotted name goes on behind a constructor, or behind a name that several rows of a module's table share.
    ConstructorHasNoMembers = "constructor-has-no-members" {
        written: NamedItem,
        constructor: NamedItem,
        /// the module in which it was found, spelled by the path that led to it; none where the path is that of the file's own module
        of_module: Option<Box<NamedModule>>,
    },
    /// A dotted name has two names or more behind `item`, and a member has no members.
    PathGoesOnBehindAMember = "path-goes-on-behind-a-member" { written: NamedItem, item: NamedItem },
    /// The whole path of the file's own module is followed by `name`, which the module has not declared so far.
    OwnPathNamesNothingDeclared = "own-path-names-nothing-declared" { written: NamedItem, name: NamedItem, why: NotDeclaredSoFar },
    /// A dotted name leads into `module`, which has several declarations of that name, not all of them constructors.
    AmbiguousInAModule = "ambiguous-in-a-module" { written: NamedItem, module: Box<NamedModule>, declarations: usize },
    /// The first name of a dotted name is an item of this file that has members, and the name of a module that a line brings in too.
    OwnItemHidesAModule = "own-item-hides-a-module" {
        written: NamedItem,
        own: NamedItem,
        /// the name under which the module is brought in
        module: Box<NamedItem>,
    },
    /// A host lends a name behind a type that has a member of that name.
    LentNameIsAMemberToo = "lent-name-is-a-member-too" { written: NamedItem, owner: NamedItem },
    /// A path goes on behind a definition that is spelled like a child of its module, in a term that a host hands over; or like the next name of a mount's path, behind a row.
    PathGoesToAChildThatIsNotInReach = "path-goes-to-a-child-that-is-not-in-reach" { written: NamedItem, definition: NamedItem, labels: Box<NamedItem>, module: Box<NamedModule> },
    /// A numeral stands in a pattern.
    NumeralInAPattern = "numeral-in-a-pattern",
    /// A quoted text stands in a pattern.
    QuotedTextInAPattern = "quoted-text-in-a-pattern",
    /// A record's braces end in `..` where a term stands.
    RestInARecordsValue = "rest-in-a-records-value",
    /// A nested action, `(← t)`, stands in a pattern.
    NestedActionInAPattern = "nested-action-in-a-pattern",
    /// A nested action, `(← t)`, stands where `←` is also a name in scope.
    NestedActionWhereTheArrowIsAName = "nested-action-where-the-arrow-is-a-name",
    /// A nested action stands where it cannot run before a statement of a `do` block: under a binder, a case, a face, a keyword's argument or a tactic's call.
    NestedActionCannotBeLifted = "nested-action-cannot-be-lifted",
    /// `(← t)` stands in no `do` block, and is no entry of a tactic's list.
    NestedActionWithNoDoBlock = "nested-action-with-no-do-block",
    /// A term goes on behind a `do` block with a name that is not the next part of an operator begun before the block.
    GoesOnBehindADoBlock = "goes-on-behind-a-do-block",
    /// A form of term that is no pattern stands where a pattern is read.
    NotAPattern = "not-a-pattern",
    /// What stands in the brackets of a pattern, or after `{x =`, is no sequence of names and brackets: an arrow or a binder, say.
    PatternExpected = "pattern-expected",
    /// Braces in a pattern hold neither one name nor `x = p`.
    ImplicitPatternOfAnotherForm = "implicit-pattern-of-another-form",
    /// Instance brackets in a term hold a name and no value.
    InstanceArgumentWithNoValue = "instance-argument-with-no-value",
    /// An arrow in the brackets of a pattern has something else than a name on one of its sides.
    HypothesisPatternOfAnotherForm = "hypothesis-pattern-of-another-form",
    /// A hypothesis pattern, `(x → h)`, stands as a component of a tuple pattern.
    HypothesisPatternInATuple = "hypothesis-pattern-in-a-tuple",
    /// A component of a tuple pattern in a clause or a case is no pattern.
    ComponentOfATuplePatternIsNoPattern = "component-of-a-tuple-pattern-is-no-pattern",
    /// A part of a tuple pattern or a record's pattern after a `λ`, before a `←` or in a `let` is neither a name, nor `_`, nor such a pattern.
    PatternOfALambdaOrALetOfAnotherForm = "pattern-of-a-lambda-or-a-let-of-another-form",
    /// The left side of a case of an `elim` is no constructor applied to patterns, nor a name or a blank after the first case.
    LeftSideOfACaseIsNoConstructor = "left-side-of-a-case-is-no-constructor" {
        /// the side, where it is one name, which is no constructor in scope
        name: Option<NamedItem>,
    },
    /// A name that catches the cases which the clauses above leave is spelled as a constructor of such a case's type, which is hidden there or not imported.
    CatchAllNamedLikeAConstructor = "catch-all-named-like-a-constructor" {
        variable: NamedItem,
        /// that constructor, as the file can write it, if it can
        constructor: Option<NamedItem>,
    },
    /// A name that is no constructor is applied to arguments in a pattern.
    VariableAppliedInAPattern = "variable-applied-in-a-pattern" { name: NamedItem, why: Box<NoConstructor> },
    /// A name part of a constructor that is not in scope was read as a variable, an argument of another, as `∷` in `x ∷ xs`. The error's place is the part.
    NamePartOfAConstructorReadAsAVariable = "name-part-of-a-constructor-read-as-a-variable" {
        name_part: NamePart,
        constructor: NamedItem,
        not_brought: Box<NotBrought>,
    },
    /// A level parameter stands where a term is read.
    LevelParameterAsATerm = "level-parameter-as-a-term" { name: NamedItem },
    /// A `mod _` block has parameters, and no definition, axiom, `data` or `record` to take them. The error's place is its first word.
    ModuleBlockDeclaresNothing = "module-block-declares-nothing",
    /// A fixity in a `mod _` block names something that the block does not declare.
    FixityOfWhatTheBlockDoesNotDeclare = "fixity-of-what-the-block-does-not-declare" { name: NamedItem },
    /// A dotted name, in a term or on a line that wants a thing of one kind (`unfolding`, `unfold … in`, `open`), is all the path of the module `module`. `written`: the whole dotted name.
    NameIsAModule = "name-is-a-module" {
        written: NamedItem,
        module: Box<NamedModule>,
    },
    /// A `use` line marked `unfoldable` names something that is no definition: a type, a constructor, a record or a field has no body.
    UnfoldableNoDefinition = "unfoldable-use-of-no-definition" { leaf: Box<Leaf> },
    /// A `use` line marked `unfoldable` names a definition whose row gives the importer no right to unfold it.
    UnfoldableNotFromHere = "unfoldable-use-of-what-does-not-unfold-here" { leaf: Box<Leaf> },
    /// A `use` line marked `unfoldable` names a definition that the importer may unfold only because it stands below the module that declares it: that right is not passed on.
    UnfoldableOnlyBelow = "unfoldable-use-of-what-unfolds-only-below" { leaf: Box<Leaf> },
    /// A leaf that is to bring a module, as that of `use a.b` is, ends at something that is no module. `write`: the line to write instead; `None` of a line that is
    /// given as data.
    EndsAtNoModule = "use-line-for-a-module-ends-at-no-module" {
        leaf: Box<Leaf>,
        write: Option<Box<crate::message::Import>>,
    },
    /// A leaf that is to bring an item, as a name in a list is, has a path that ends at a module and at no item. `path`: that module, spelled by the full path that the line names it by.
    /// `table`: the module whose table has the module's row and no item's; `None`: the path is the module's own.
    EndsAtAModule = "use-line-for-an-item-ends-at-a-module" {
        path: Box<NamedModule>,
        table: Option<Box<NamedModule>>,
        instead: ToBringTheModule,
    },
    /// `name` is a row of this module's table already, and a module has one thing under one name (but for constructors that share one). The error's place is where the name is wanted a second time. (An item that a leaf brings
    /// under the name of a child has a code of its own: `import-under-the-name-of-a-child`.)
    AlreadyANameOfThisModule = "already-a-name-of-this-module" {
        /// spelled as a text writes it
        name: NamedItem,
        made_by: MadeARow,
        wanted_for: WantedFor,
    },
    /// A line brings a name under `local`, and the module has a child of that name. `given`: the host gives that child, and no `mod` line of the text declares it. (What else wants the name
    /// of a child, or of anything else that is a row of the module's table: `already-a-name-of-this-module`.)
    UnderAChildsName = "import-under-the-name-of-a-child" {
        leaf: Box<Leaf>,
        local: NamedItem,
        given: bool,
    },
    /// A line brings a name under `local`, under which an earlier line has brought `taken_by`, which is something else.
    UnderATakenName = "import-under-a-name-that-is-taken" {
        leaf: Box<Leaf>,
        local: NamedItem,
        taken_by: NamedItem,
    },
    /// Two constructors may share a spelling only if the order of the lines decides nothing between them.
    ImportsClash = "imports-clash" {
        leaf: Box<Leaf>,
        clash: Box<Clash>,
    },
    /// The path goes on behind `leaf.name`, which several constructors of the table share.
    ThroughAConstructor = "use-path-through-a-constructor" {
        leaf: Box<Leaf>,
        member: NamedItem,
    },
    /// The path ends `head.member`, where `head`, which is `leaf.name`, is a row that denotes no module, and no row can be made for `member`. (`member` has a whole name where it is a
    /// constructor that the table does not pass on.)
    EndsInNoItem = "use-path-ends-in-no-item" {
        leaf: Box<Leaf>,
        member: NamedItem,
        why: NoItem,
    },
    /// A line brings a module in under a name under which an earlier line has brought in another module, `holds`. `write`: the line under a name of the author's choice.
    ModulesNameNamesAnother = "module-under-the-name-of-another-module" {
        line: Box<ModuleBrought>,
        holds: NamedModule,
        write: Box<crate::message::Import>,
    },
    /// A line brings a module in under a second name: a file has one name for a module.
    ModuleHasAnotherName = "module-is-brought-in-under-another-name" {
        line: Box<ModuleBrought>,
        already_as: NamedItem,
    },
    /// A `use` line takes a module at another number of levels than the module's `mod … where` line has. The error's place is the module's path.
    WrongNumberOfLevelsForAModule = "wrong-number-of-levels-for-a-module" {
        module: NamedModule,
        takes: usize,
        given: usize,
    },
    /// A `use` line applies a module that has arguments already, from a row on the path or from another line of the file. The error's place is the module's path.
    ModuleIsAppliedAlready = "module-is-applied-already" { module: NamedModule },
    /// Two lines with `..` name modules that do not take the same parameters. The error's place is the second module's path.
    TwoDotsForOtherParameters = "two-dots-for-other-parameters" { module: NamedModule, first: NamedModule },
    /// A level that a `use` line gives to a module is beyond the bound on written levels.
    LevelForAModuleIsTooLarge = "level-for-a-module-is-too-large",
    /// A blank stands among the levels that a `use` line gives to a module.
    BlankLevelForAModule = "blank-level-for-a-module",
    /// A `use` line takes a child of the file's module at levels, under the child's own name. The error's place is that name.
    ChildAppliedUnderItsName = "child-applied-under-its-name",
    /// A `use` line gives terms to a module whose `mod … where` line binds none.
    ModuleTakesNoTerms = "module-takes-no-terms" { module: NamedModule },
    /// A `use` line begins at a named block that the file has further down. The error's place is its path.
    LineBeginsAtABlockBelow = "line-begins-at-a-block-below" { line: u64 },
    /// A `use` line gives terms to a named block that has no parameter but those which the place shares.
    BlockTakesNoTerms = "block-takes-no-terms" { module: NamedModule },
    /// A `use` line marked `pub` that is read after the `mod … where` line passes on a module to which it comes by a private name.
    PrivateModuleIsNotPassedOn = "private-module-is-not-passed-on" { module: NamedModule },
    /// What a `use` line gives to a module is read as an operator's application.
    ArgumentsOfAModuleAreNoList = "arguments-of-a-module-are-no-list",
    /// A `use` line among declarations is marked `pub` or `unfoldable`. The error's place is the word `use`.
    MarkOnAUseAmongDeclarations = "mark-on-a-use-among-declarations",
    /// A `use` line marked `pub` among declarations gives terms, names a level, or passes on what a line has applied.
    PubLineInABlockGivesArguments = "pub-line-in-a-block-gives-arguments",
    /// A `use` line among declarations has `..`.
    TwoDotsBelowTheHeader = "two-dots-below-the-header",
    /// A dotted name begins at a named block that the file has further down. `project`: a definition in scope has the block's name, and this is what follows the dot.
    PathBeginsAtABlockBelow = "path-begins-at-a-block-below" {
        written: NamedItem,
        block: Box<NamedItem>,
        line: u64,
        project: Option<Box<NamedItem>>,
    },
    /// A `use` line marked `pub` in a named block passes on an item of the file that does not take all the parameters of that block.
    BlockTakesMoreThanItPassesOn = "block-takes-more-than-it-passes-on" { name: NamedItem },
    /// A `use` line marked `pub` among declarations, or in a named block, passes on a module.
    ModulePassedOnAmongDeclarations = "module-passed-on-among-declarations",
    /// A glob stands below the header.
    GlobAmongDeclarations = "glob-among-declarations",
    /// A `use` line gives arguments to a named block in which it stands.
    BlockIsAppliedInsideItself = "block-is-applied-inside-itself" { module: NamedModule },
    /// A named block stands in a module under a plug-in's root. The error's place is the block's name.
    NamedBlockInAPluginsLibrary = "named-block-in-a-plugins-library",
    /// A named block declares a name that is a member's of the type `of`, which is declared beside the block under the block's name.
    NameInABlockIsAMembers = "name-in-a-block-is-a-members" { name: NamedItem, of: Box<NamedItem> },
    /// A `use` line among declarations takes `name` from `of`, a named block and a type too, and the type has another member of that name.
    LeafIsAMemberBesideABlock = "leaf-is-a-member-beside-a-block" { name: NamedItem, of: Box<NamedItem> },
    /// The path of a `use` line among declarations begins with the whole path of the file's own module.
    UseOfTheFilesOwnPath = "use-of-the-files-own-path",
    /// A `use` line among declarations brings a name that a variable, a declaration, a child or another line has, here or further down.
    NameOfAUseIsBoundHere = "name-of-a-use-is-bound-here" { name: NamedItem },
    /// A `use` line among declarations brings a name that is a named block's.
    NameOfAUseIsABlocks = "name-of-a-use-is-a-blocks" { name: NamedItem },
    /// A `use` line gives terms to a named block that has no `pub` item.
    BlockShowsNothingToApply = "block-shows-nothing-to-apply" { module: NamedModule },
    /// A `use` path leads to no module that can be had: that of an empty list, or of a line that gives terms or stands among declarations.
    PathOfAUseLeadsToNoModule = "path-of-a-use-leads-to-no-module" { path: NamedItem },
    /// A name among the levels that a `use` line gives to a module is no level parameter in scope.
    NoLevelOfTheModuleLine = "no-level-of-the-module-line" { name: NamedItem },
    /// A module passes a name on at arguments over its own parameters, and the path takes that module without them.
    PassedOnAtLevelsThatAreNotGiven = "passed-on-at-levels-that-are-not-given" { name: NamedItem },
    /// A `use` line gives levels to a path that names no module, or takes a glob or a name of a child module from it. The error's place is the path.
    LevelsReachNoModule = "levels-reach-no-module",
    /// A `where`-bound function has the name of a variable that would hide it wherever it could be used.
    WhereFunctionNamedLikeAVariable = "where-function-named-like-a-variable" {
        function: NamedItem,
        /// the variable is a parameter of an enclosing `mod _` block; else it is bound in an enclosing clause
        of_a_module: bool,
    },
    /// A `where`-bound function declares level parameters.
    WhereFunctionDeclaresLevels = "where-function-declares-levels" { function: NamedItem },
    /// A `where`-bound function has the name of a function that its block stands under.
    WhereFunctionNamedLikeTheFunctionAbove = "where-function-named-like-the-function-above" { function: NamedItem },
    /// A `where`-bound function has the name of a member of the group that is being defined.
    WhereFunctionNamedLikeAMemberOfTheGroup = "where-function-named-like-a-member-of-the-group" { function: NamedItem },
    /// A block declares a name that it has already: it has declared it, an `open` has brought it, or, of a `mod _` block, the enclosing block has it. (TO COME: what has the name.)
    DeclaredAlreadyInThisBlock = "declared-already-in-this-block" { name: NamedItem },
    /// A group of declarations that are defined together declares a name twice.
    DeclaredAlreadyInThisGroup = "declared-already-in-this-group" { name: NamedItem },
    /// A declaration in a `mod _` block has the name of one of the block's parameters.
    RedeclaresAParameterOfTheModule = "redeclares-a-parameter-of-the-module" { name: NamedItem },
    /// A clause of a `where` block stands before any signature of its function.
    ClauseOfAWhereBlockBeforeItsSignature = "clause-of-a-where-block-before-its-signature",
    /// A `where` block holds something other than fixity declarations, `open` lines, signatures and clauses. (No text is known to reach it: the parser refuses each such thing.)
    NotForAWhereBlock = "not-for-a-where-block",
    /// Two constructors of a `mutual` block's data types have one name.
    DeclaredTwiceInAMutualBlock = "declared-twice-in-a-mutual-block" { constructor: NamedItem },
    /// A `mutual` block holds a declaration that cannot stand in one.
    NotForAMutualBlock = "not-for-a-mutual-block" { what: NotInAMutualBlock },
    /// An `unfolding` line stands among the members of a `mutual` block, under a signature or loose: the block has one line, which comes first.
    UnfoldingLineOfAMember = "unfolding-line-of-a-member-of-a-mutual-block",
    /// An `unfolding` line stands neither directly under a signature nor first in a block.
    UnfoldingLineOutOfPlace = "unfolding-line-out-of-place",
    /// An `unfolding` line stands under another.
    SecondUnfoldingLine = "second-unfolding-line",
    /// An `unfolding` line stands under an axiom, which has no body.
    UnfoldingLineUnderAnAxiom = "unfolding-line-under-an-axiom" { axiom: NamedItem },
    /// An axiom stands in a `mutual` block.
    AxiomInAMutualBlock = "axiom-in-a-mutual-block",
    /// A member of a `mutual` block is marked `unfoldable` or `abbrev`: the mark stands on the block.
    MarkOnAMemberOfAMutualBlock = "mark-on-a-member-of-a-mutual-block" { mark: MarkOfABody },
    /// A fixity line names what is no operator's name.
    FixityOfNoOperator = "fixity-of-no-operator" { name: NamedItem },
    /// A fixity line names a parameter of an enclosing `mod _` block, whose fixity is declared in the block that binds it.
    FixityOfAParameterOfAnEnclosingBlock = "fixity-of-a-parameter-of-an-enclosing-block" { parameter: NamedItem },
    /// A block has two fixity lines for one name.
    FixityTwiceInABlock = "fixity-twice-in-a-block" {
        name: NamedItem,
        /// where the first of the two lines names it
        first_at: crate::span::Span,
    },
    /// A fixity line gives a constructor of the file another fixity than the constructor of that name that a `use` line brings.
    FixityOfASharedConstructor = "fixity-of-a-shared-constructor" {
        name: NamedItem,
        /// the fixity that the `use` line brings
        brought: Fixity,
    },
    /// The head of an application in a pattern is a name that is no constructor's.
    ConstructorExpectedAtTheHead = "constructor-expected-at-the-head-of-a-pattern",
    /// A pattern has the bare name of something that is being declared and is no constructor, such as the function of the clause.
    NameBeingDeclaredInAPattern = "name-being-declared-in-a-pattern",
    /// A variable that is bound already stands in a pattern, under the spelling of a constructor or of an operator's section: any other name in a pattern binds anew.
    BoundVariableInAPattern = "bound-variable-in-a-pattern",
    /// An item that is no constructor stands in a pattern.
    ItemInAPattern = "item-in-a-pattern",
    /// A hypothesis pattern `(x → h)` is an argument of the function that a clause defines.
    HypothesisPatternAsAnArgument = "hypothesis-pattern-as-an-argument",
    /// The head of an application in a pattern is neither a name nor a constructor.
    ConstructorApplicationExpected = "constructor-application-expected",
    /// Level arguments stand in a pattern. (No text is known to reach it: braces in a pattern are refused where they are read.)
    LevelArgumentsInAPattern = "level-arguments-in-a-pattern",
    /// A clause's left side is no sequence of the function and patterns. (No text is known to reach it: the parser reads none.)
    LeftSideOfAClauseOfAnotherForm = "left-side-of-a-clause-of-another-form",
    /// A call of a tactic gives one of the tactic's options twice.
    OptionOfATacticTwice = "option-of-a-tactic-twice" {
        /// the tactic, by the name or the path that the call has, as antt keeps it: with no escape
        tactic: NamedItem,
        /// the option's word
        option: NamedItem,
    },
    /// An option's word behind a call is also a part of an operator in scope, or, if the call states its type, a name there.
    OptionOrArgument = "option-or-argument" { tactic: NamedItem, option: NamedItem },
    /// The numeral after an option of a tactic is above `most`.
    NumberOfAnOptionTooLarge = "number-of-an-option-too-large" { option: NamedItem, most: u64 },
    /// A binder has the spelling of a name part of an operator in scope.
    NamePartCannotBeBound = "name-part-cannot-be-bound" { name: NamedItem },
    /// A word is both a name part of an operator and a name in scope, and the text could be read either way.
    NamePartIsANameToo = "name-part-is-a-name-too" {
        name: NamedItem,
        operator: NamedItem,
        /// the name is being declared here, or is taken further down, so that `(name)` is refused too
        the_name_is_refused_here: bool,
    },
    /// A binder has the name of a level parameter in scope.
    LevelParameterBoundAgain = "level-parameter-bound-again" { name: NamedItem },
    /// A record's pattern names a field twice.
    FieldStandsTwiceInAPattern = "field-stands-twice-in-a-pattern" { field: NamedItem },
    /// A record type names a field twice.
    FieldStandsTwiceInARecordType = "field-stands-twice-in-a-record-type" { field: NamedItem },
    /// An argument of a tactic's call, a `ruleset`'s list or the last argument of `coe` is no atom.
    AtomicExpressionExpected = "atomic-expression-expected",
    /// A cofibration variable stands where a dimension is read.
    CofibrationWhereADimensionIsRead = "cofibration-where-a-dimension-is-read" { name: NamedItem },
    /// A name that is not in scope stands where a dimension is read.
    NoSuchDimension = "no-such-dimension" { name: NamedItem },
    /// A name that is no cofibration variable in scope stands where a cofibration is read.
    NoSuchCofibration = "no-such-cofibration" { name: NamedItem },
    /// A name stands where a cofibration has `∧`, `∨` or `∀`, and is not the prelude's.
    NoConnective = "no-connective" {
        name: NamedItem,
        /// it is spelled like the prelude's, which it hides
        hidden: bool,
    },
    /// A variable or an item stands where a level is read.
    NotALevel = "not-a-level" {
        /// (`whole()` is `None`: that something has the name is all that is asked.)
        name: NamedItem,
    },
    /// A declaration's level parameter has the name of one in scope.
    LevelParameterAlreadyInScope = "level-parameter-already-in-scope" { name: NamedItem },
    /// A `do` block needs an operator that is not in scope where it stands.
    NoOperatorForADoBlock = "no-operator-for-a-do-block" {
        operator: NamedItem,
        wanted_by: WantsAnOperator,
    },
    /// A tactic's list stands in square brackets.
    ListOfATacticInSquareBrackets = "list-of-a-tactic-in-square-brackets",
    /// A section of an operator stands as a pattern.
    SectionAsAPattern = "section-as-a-pattern",
    /// A `mutual` block of data types alone has a mark or a line that speaks of bodies.
    MarkOnAMutualBlockOfDataTypes = "mark-on-a-mutual-block-of-data-types" { word: WordOfABody },
    /// A `mutual` block is marked `unfoldable` and `abbrev`, and has no `unfolding` line: it unfolds everywhere already.
    UnfoldableOnAnAbbreviatedBlock = "unfoldable-on-an-abbreviated-block",
    /// A fixity line names what its block does not declare.
    FixityOfWhatIsNotDeclaredHere = "fixity-of-what-is-not-declared-here" { name: NamedItem },
    /// A name that has a fixity in a `mod _` block has one in the enclosing block already.
    FixityOfAModuleBlockDeclaredOutside = "fixity-of-a-module-block-declared-outside" { name: NamedItem },
    /// A signature has no clause after it, and is not marked `axiom`.
    DeclaredButNotDefined = "declared-but-not-defined" {
        name: NamedItem,
        /// it is a `where`-bound function, which cannot be an axiom
        in_a_where_block: bool,
    },
    // (this and the ten that follow: bugs in a front end)
    /// A host lends a global under a string that is no name's canonical spelling. (A bug in the front end.)
    LentUnderNoCanonicalSpelling = "lent-under-no-canonical-spelling" {
        /// the string, as the host gave it
        given: NamedItem,
    },
    /// A host lends a global that is no row of the session's table.
    LentGlobalIsNoRow = "lent-global-is-no-row" { under: NamedItem },
    /// A host lends two constructors of one data type under one name.
    TwoConstructorsOfOneTypeLent = "two-constructors-of-one-type-lent" { data_type: NamedItem, under: NamedItem },
    /// A host lends two things under one name, and they are not both constructors.
    TwoThingsLentUnderOneName = "two-things-lent-under-one-name" { under: NamedItem },
    /// A host lends something behind names alone, and gives fewer than two names.
    LentBehindNoName = "lent-behind-no-name" { under: NamedItem },
    /// A host lends one name with two fixities, or with one and with none.
    LentWithTwoFixities = "lent-with-two-fixities" {
        name: NamedItem,
        /// the fixity that it was lent with first, if with any
        first: Option<Fixity>,
        /// that of the row which is refused
        then: Option<Fixity>,
    },
    /// A host's `open` names a field by a path of no names or of several.
    OpenedFieldIsAPath = "opened-field-is-a-path" {
        /// the names in their canonical spellings, with dots between them
        given: NamedItem,
    },
    /// A host's `open` names a field that the record has not.
    RecordHasNoFieldThatAHostOpens = "record-has-no-field-that-a-host-opens" { record: NamedItem, field: NamedItem },
    /// The name that a host's `open` gives a field is that of a variable which the host lends, and which would hide it.
    OpenedNameIsALentVariable = "opened-name-is-a-lent-variable" { name: NamedItem },
    /// A host both opens and lends a name, or opens it twice.
    OpenedAndLent = "opened-and-lent" { name: NamedItem },
    /// A variable that a host lends is spelled like a name part of an operator in scope. (The words are for the author of the host's text, whose parameter the variable is. The operator may have come by an import of theirs, or be lent by the host.)
    LentVariableIsANamePart = "lent-variable-is-a-name-part" { variable: NamedItem, operator: NamedItem },
    /// A name that an `open` line of a `where` block brings is spelled like a function in whose clause, or in whose `mutual` block, the line stands.
    OpenedNameIsBeingDeclared = "opened-name-is-being-declared" { name: NamedItem },
    /// An `open` line of a `where` block lists an operator for which the block declares no fixity, and the record was not found ahead of the text below, though the function's own run finds no other fault; or that run finds another record.
    RecordOfAnOpenIsNotTold = "record-of-an-open-is-not-told" { operator: NamedItem },
    /// The name that an `open` line gives a field is that of a variable in scope, which would hide it.
    OpenedNameIsAVariable = "opened-name-is-a-variable" { name: NamedItem },
    /// An `open` line gives two fields one name.
    OpenedTwice = "opened-twice" { name: NamedItem },
    /// A name after `unfolding` or `unfold` is that of something which is no definition.
    NamedToUnfoldIsNoDefinition = "named-to-unfold-is-no-definition" {
        name: NamedItem,
        after: UnfoldWord,
        /// it is a local variable; else something else that is no definition: an item, a function of a `where` block, a name that an `open` brought
        a_variable: bool,
    },
    /// A dotted name after `unfolding` or `unfold` leads into a module that has no definition under that name: it has something else, or nothing. The error's place is the name.
    NamedToUnfoldIsNoDefinitionOfItsModule = "named-to-unfold-is-no-definition-of-its-module" {
        name: NamedItem,
        after: UnfoldWord,
    },
    /// A name after `unfolding` or `unfold` is written like a member: behind the name of a record or a data type, and a dot. No member has a body that the word
    /// could open. The error's place is the name.
    NamedToUnfoldIsWrittenLikeAMember = "named-to-unfold-is-written-like-a-member" {
        name: NamedItem,
        after: UnfoldWord,
        /// what stands before the last dot
        of: Box<Owner>,
        it_is: WrittenLikeAMember,
    },
    /// An `unfolding` line names the definition that it belongs to, or a function of the `mutual` block that it belongs to.
    UnfoldingOfItself = "unfolding-of-itself" {
        name: NamedItem,
        /// the line belongs to several functions, those of a `mutual` block; else to one definition, which may be the one function of such a block
        one_of_several: bool,
    },
    /// A definition is named twice after one `unfolding` or `unfold`.
    NamedTwiceToUnfold = "named-twice-to-unfold" { name: NamedItem, after: UnfoldWord },
    /// Definitions of other modules that are named after `unfolding` or `unfold` are not marked `unfoldable`, or did not come with that mark. All such names of the line are told at once.
    CannotBeUnfoldedHere = "cannot-be-unfolded-here" {
        /// each spelling of the line once, in the line's order: a definition that the line names by two spellings stands twice
        definitions: Vec<NamedItem>,
        after: UnfoldWord,
    },
    /// A definition heads a pattern, and its call computes to no pattern over its arguments, or the pattern gives it other arguments.
    DefinitionIsNoPattern = "definition-is-no-pattern" { definition: NamedItem, why: Box<NoPattern> },
    /// An axiom's signature is followed by clauses.
    AxiomWithClauses = "axiom-with-clauses" { axiom: NamedItem },
    /// An `abbrev` with no `unfolding` line is marked `unfoldable`. (A group that a host builds is told the like by the session: [`Finding::MarkedUnfoldableAndUnfoldsAlready`].)
    UnfoldableOnAnAbbreviationWithNoLine = "unfoldable-on-an-abbreviation-with-no-line" { name: NamedItem },
    /// A data type declares one constructor twice.
    ConstructorDeclaredTwice = "constructor-declared-twice" { constructor: NamedItem },
    /// A field of a record is named like a parameter of the record.
    FieldNamedLikeAParameterOfItsRecord = "field-named-like-a-parameter-of-its-record" { name: NamedItem },
    /// The fields below an `open` line of a record's body cannot be read, since what the line brings was not found ahead of them, though the record's own run gets past the line; or that run finds another record. The error's place is the `*`, or a listed operator.
    RecordOfAnOpenedFieldIsNotTold = "record-of-an-opened-field-is-not-told",
    /// An `open` line of a record's body is marked `pub`, and its field is not. The error's place is the mark.
    PublicOpenOfAPrivateField = "public-open-of-a-private-field" { field: NamedItem },
    /// A fixity line in a record's body names what is no field of the record, and is listed by none of its `open` lines.
    FixityOfNoFieldOfTheRecord = "fixity-of-no-field-of-the-record" { name: NamedItem },
    /// A `ruleset` is `pub` and a member of it is not.
    PublicRulesetWithAPrivateMember = "public-ruleset-with-a-private-member" {
        set: NamedItem,
        member: NamedItem,
        /// what would have to be marked `pub`
        to_mark: ToMarkPublic,
    },
    /// An entry of `instances` is no bare name of a definition that is marked `instance`, nor of such a set.
    EntryOfInstancesIsNoInstance = "entry-of-instances-is-no-instance",
    /// An entry of `instances` in a module or block with parameters comes from a `use` line that applies its module.
    EntryOfInstancesIsGivenArguments = "entry-of-instances-is-given-arguments",
    /// A set stands in a named block, the file's own line or a block around it has parameters, and it is `pub` or stands in a `mod _` there. The error's place is the first entry.
    SetUnderParameters = "set-under-parameters" {
        /// it is not `pub`, and stands in a `mod _` in that block
        in_a_section: bool,
    },
    /// A set that `instances` declares stands in a `ruleset`, or in the list of a tactic's call.
    InstancesInAList = "instances-in-a-list" { set: NamedItem },
    /// Syntax that a `use` line brought stands in a pattern.
    SyntaxInAPattern = "syntax-in-a-pattern" { syntax: NamedItem },
    /// A variable that a host gives has a number past the end of the name table that came with the term. (A bug in the front end.)
    VariableOfAHostPastTheNameTable = "variable-of-a-host-past-the-name-table" {
        /// the name that it is lent as, or the key that it is handed over under, which is given as it is
        name: NamedItem,
        given: HowAHostGaveAVariable,
    },
    /// A binder is named like a parameter of an enclosing `mod _` block, with which it would share a telescope.
    NamedLikeAParameterOfAnEnclosingBlock = "named-like-a-parameter-of-an-enclosing-block" {
        name: NamedItem,
        it_is: SharesTheTelescope,
    },
    /// One name is bound twice where the names are bound together.
    BoundTwice = "bound-twice" { name: NamedItem, in_one: BindsTogether },
    /// A name that means a constructor or a `pattern abbrev` stands where names are only bound.
    ConstructorWhereNamesAreBound = "constructor-where-names-are-bound" {
        constructor: NamedItem,
        place: OnlyBindsNames,
        /// it is a `pattern abbrev`
        pattern_abbrev: bool,
    },
    /// A name that is to be declared or bound begins syntax that a `use` line brought.
    NameBeginsSyntax = "name-begins-syntax" {
        /// in its canonical spelling, with no escape added
        name: NamedItem,
    },
    /// A name with a hole in it is no operator's name: its holes and name parts do not alternate.
    NotAUsableName = "not-a-usable-name" {
        /// in its canonical spelling, with no escape added
        name: NamedItem,
    },
    /// A name stands where a term, a pattern or an `unfolding` line reads one, and nothing binds it. `what`: the name, what antt knows of why nothing binds it, and what it may have been
    /// meant to be.
    NotInScope = "not-in-scope" { what: Box<NotInScope> },
    /// The line asks for syntax, and the module exports an ordinary name of that spelling.
    NameAsSyntax = "name-brought-in-as-syntax" { leaf: Box<Leaf> },
    /// The line asks for syntax of a module that exports none.
    NoSyntax = "module-has-no-syntax" { leaf: Box<Leaf> },
    /// The line asks for syntax that the module does not export. `has`: what it does export, at least one.
    NoSuchSyntax = "module-has-no-such-syntax" {
        leaf: Box<Leaf>,
        has: Vec<NamedItem>,
    },
    /// The name that the line gives the syntax here has not the shape of a name of syntax.
    CannotNameSyntax = "cannot-name-syntax" {
        leaf: Box<Leaf>,
        local: NamedItem,
    },
    /// An `unfolding` line, or an `unfold … in`, names what is no definition. (The elaborator finds it, in a tree that a front end built: a text is told so by the scope checker.)
    UnfoldingOfNoDefinition = "unfolding-of-no-definition" { item: NamedItem },
    /// An `unfolding` line, or an `unfold … in`, names a definition of another module that is not marked `unfoldable`. (The elaborator finds it, in a tree that a front end built: a text
    /// is told so by the scope checker.)
    UnfoldingOfWhatDoesNotUnfoldHere = "unfolding-of-what-does-not-unfold-here" { definition: NamedItem },
    // found by the core
    /// A record's pattern takes apart a value of a declared record, and the file may not name some of the record's fields.
    PatternOfARecordWithPrivateFields = "pattern-of-a-record-with-private-fields" {
        record: NamedItem,
        private: Vec<NamedItem>,
    },
    /// A record value is made of a declared record, and the file may not name some of the record's fields.
    RecordValueWithPrivateFields = "record-value-with-private-fields" {
        record: NamedItem,
        private: Vec<NamedItem>,
    },
    /// A field tail helper of a constructor is named at a position that has none.
    NoTailHelperAtThePosition = "no-tail-helper-at-the-position" {
        constructor: NamedItem,
        position: usize,
    },
    /// What other modules see of `declared`, which is `pub`, names `hidden` once antt has filled in what the text leaves out, and they cannot unfold it.
    HiddenInWhatIsShown = "hidden-name-in-what-other-modules-see" {
        declared: NamedItem,
        hidden: Box<NamedItem>,
        /// the definition in whose body it stands, if that is another one
        through: Option<Box<NamedItem>>,
        /// it is in the type of `declared`, not in its body
        in_the_signature: bool,
        /// an `unfold … in` opens it
        by_a_form: bool,
        /// with the rest of its `mutual` block
        in_a_block: bool,
        /// the sentence offers to name it on the `unfolding` line of `declared`
        may_go_on_the_line: bool,
        /// `declared` is `unfolding K = (f, g)`
        a_bundle: bool,
        /// `hidden` is
        of_a_bundle: bool,
    },
    /// A dotted name after `unfolding` or `unfold` leads into a module that has a row of that spelling, which this file does not see. The error's place is the name.
    NamedToUnfoldIsPrivate = "named-to-unfold-is-private" {
        name: NamedItem,
        after: UnfoldWord,
        /// the module that has the row
        private_to: Box<NamedModule>,
        /// that is a named block
        a_block: bool,
    },
    /// A field is named that is private to its record's module and the modules below it.
    PrivateField = "private-field" {
        field: NamedItem,
        record: Box<NamedItem>,
        /// the record's module, where whoever finds this knows it. (The elaborator, of a projection, leaves it out: `record`'s own `module` has it there.)
        module: Option<Box<NamedModule>>,
    },
    /// A `mutual` block holds `data` declarations and definitions, and its `data` declarations mention none of its functions. The error's place is the first function's name.
    MutualBlockOfDataAndDefinitions = "mutual-block-of-data-and-definitions" { first_function: NamedItem },
    /// A `data` declaration of a `mutual` block mentions functions of the block, and none of them leads back to it. The error's place is the first such mention.
    MutualBlockOnlyNeedsSplitting = "mutual-block-only-needs-splitting" {
        data: NamedItem,
        /// the functions that it mentions, in the order of the mentions
        functions: Vec<NamedItem>,
        /// they, and all that they use of the block: what is to be declared before it
        before: Vec<NamedItem>,
    },
    /// A definition is marked `unfoldable`, is not abstract, and unfolds nothing itself. (No text reaches it: the scope checker tells a text so, at the word, in its own words. A group
    /// that a host builds does.)
    MarkedUnfoldableAndUnfoldsAlready = "marked-unfoldable-and-unfolds-already" { definition: NamedItem },
    /// A `mutual` block of functions is marked `unfoldable`, is not abstract, and unfolds nothing itself. (No text reaches it, as for one definition: `marked-unfoldable-and-unfolds-already`.)
    MutualBlockMarkedUnfoldableAndUnfoldsAlready = "mutual-block-marked-unfoldable-and-unfolds-already",
    /// A module that a check was asked for by name could not be loaded. The error has no place in a text.
    ModuleCouldNotBeLoaded = "module-could-not-be-loaded" { module: Box<NamedModule>, why: Box<NotYet> },
    /// The native extensions that the project file names cannot be enabled. The error has no place in a text.
    NativeExtensionsOfTheProjectRefused = "native-extensions-of-the-project-refused" { why: Box<NotYet> },
    /// A mount of the project is ill made, or lies where a module is declared too. The error has no place in a text.
    MountOfTheProjectRefused = "mount-of-the-project-refused" { why: Box<NotYet> },
    /// Of a module the session has only a checked file that a lower step of the build wrote, and it cannot be used. There is no text to check in its place.
    CheckedFileOfALowerStepCannotBeUsed = "checked-file-of-a-lower-step-cannot-be-used" {
        module: Box<NamedModule>,
        why: Box<NotYet>,
        /// The sentence goes on to say that the lower steps be run again. It does not where an import cannot be had or was stopped, or where the file was made under other options.
        run_them_again: bool,
    },
    /// A module of a lower step of the build came with no checked file that can be used. So it was checked again from its source, and a line of it was refused for what it names in a library
    /// that this check was not handed. The line may be sound.
    ModuleOfALowerStepCheckedAgain = "module-of-a-lower-step-checked-again" {
        module: Box<NamedModule>,
        /// the library that the check was not handed
        library: Box<NamedItem>,
        /// the line's refusal
        refusal: HeldMessage,
    },
    /// A declaration was refused in the lower step of the build that checked its module. What this check was handed has its name, and not the reason.
    RefusedInALowerStep = "refused-in-a-lower-step",
    /// The check of a module asked another module for a name or for its levels, or went through its table, or looked for a module under a library. Of that module or library this check has at most what a lower
    /// step of the build carried, and that lacks names which the asker could see. So antt cannot tell whether the name is there. The error's place is the start of the text of the module that asked.
    AskedOfAPartThatLacksNames = "asked-of-a-part-that-lacks-names" { module: Box<NamedModule> },
    /// A path in a module's text leads into a module that was stopped, or whose native extension is not enabled, or begins at a root that cannot be had; or a tactic is called whose own set cannot be had. No declaration of the module was refused: a plug-in dropped the
    /// refusal, or none was made. So antt cannot tell what the text means. The error's place is the start of the text.
    WentOnWithoutAModule = "went-on-without-a-module" { module: Box<NamedModule>, why: Box<NotYet> },
    /// A module is not at hand, and the part of it that a lower step of the build wrote cannot be used.
    PartFromALowerStepCannotBeUsed = "part-from-a-lower-step-cannot-be-used" {
        module: Box<NamedModule>,
        why: Box<NotYet>,
        /// The sentence goes on to say that that step be run again with this build of antt. It does not where an import cannot be had or was stopped, or where the part was made under other options.
        run_it_again: bool,
    },
    /// A module's plug-in gives it a tactic under a name that the module has already. The error's place is the start of the module's text.
    PluginGivesATacticOfATakenName = "plug-in-gives-a-tactic-of-a-taken-name" {
        name: Box<NamedItem>,
        /// the plug-in, as it describes itself
        plugin: Box<NamedItem>,
    },
    /// `(r → h)` stands on a field of a constructor pattern that is nested in the case's own: only the fields of the case's own constructor have hypotheses (the matches specification, 12.4).
    MatchHypothesisOnANestedPattern = "match-hypothesis-on-a-nested-pattern" {
        of: Box<Of>,
        /// the name `h`
        named: Box<NamedItem>,
        /// the nested pattern
        pattern: Span,
    },
    /// `(r → h)` stands in a pattern of a function's clause. It belongs to a case of an `elim` expression; a clause writes the recursive call (the matches specification, 4.1).
    MatchHypothesisNamedInAClause = "match-hypothesis-named-in-a-clause" {
        of: Box<Of>,
        /// the name `h`; none at `(r → _)`
        named: Option<Box<NamedItem>>,
    },
    /// One name is bound at two places of a clause's left-hand side, or of a case's pattern (the matches specification, 4.1).
    MatchNameBoundTwice = "match-name-bound-twice" {
        of: Box<Of>,
        /// the name
        variable: Box<NamedItem>,
        /// every place at which it is bound
        places: Vec<Span>,
    },
    // What the operator parser finds (`fixity.rs`), from here to the end. It states an operator by its spelling alone: it knows one by its number in the table of operators.
    /// Where an operand is to begin stands a name part that wants one before it. The error's place is the part.
    OperandMissingBeforeAPart = "operand-missing-before-a-name-part" {
        part: NamePart,
        /// An operator that was begun further left awaits this part next, so that it ends the argument place in which the operand is missing. `false`: it is the first part of an infix or a
        /// postfix operator.
        awaited: bool,
    },
    /// Where an operand is to begin stands the built-in `×`.
    OperandMissingBeforeTimes = "operand-missing-before-times",
    /// The expression ends where an operand is to begin. The error's place is its end.
    OperandMissingAtTheEnd = "operand-missing-at-the-end",
    /// An argument place inside operators that are begun is empty. The error's place is what stands there, or the end of the expression.
    ArgumentPlaceOfAnOperatorIsEmpty = "argument-place-of-an-operator-is-empty" {
        /// the operators that are begun and may still be meant, in the order in which they are tried
        operators: Vec<NamedItem>,
        /// those of their parts that would end the place, each once
        ended_by: Vec<NamePart>,
        /// A part that stands there, begins no operand and wants one before it. `None`: a part that ends the place stands there, or the expression ends.
        before: Option<NamePart>,
        /// Nothing but the operators' first part is read, their names begin with it, and no part that ends the place stands there: that part, which may have been meant as a variable.
        only_part_read: Option<NamePart>,
    },
    /// After an argument of operators that are begun, none of the parts follows with which one of them goes on. The error's place is what stands there, or the end of the expression.
    PartExpectedToContinue = "name-part-expected-to-continue-an-operator" {
        /// for each of `begun`, in their order, the part with which it goes on: so one part can stand here twice
        expected: Vec<NamePart>,
        begun: Vec<NamedItem>,
        /// nothing but the operators' first part and that argument is read, and their names begin with the part: that part, which may have been meant as a variable
        only_part_read: Option<NamePart>,
        /// the expression ends there
        at_the_end: bool,
    },
    /// After a whole expression stands the first part of a prefix or a closed operator that cannot be an argument as it stands.
    ApplicationAsAnArgument = "application-of-an-operator-as-an-argument" {
        part: NamePart,
        /// every operator in scope that has the part, in name order
        operators: Vec<NamedItem>,
    },
    /// A name part stands where no operator that has it is open, and it begins none.
    PartCannotStandHere = "name-part-cannot-stand-here" {
        part: NamePart,
        /// every operator in scope that has the part, in name order
        operators: Vec<NamedItem>,
    },
    /// After a whole expression stands a section.
    SectionAsAnArgument = "section-as-an-argument" { operator: NamedItem },
    /// After a whole expression stands `(x : A) ×`.
    SigmaBinderAfterAnOperand = "sigma-binder-after-an-operand",
    /// After a whole expression stands an item that cannot go on with it and is no name part, section or `(x : A) ×`: a projection behind the application of a postfix operator, say.
    CannotContinueTheExpression = "cannot-continue-the-expression",
    /// Two infix or postfix operators begin with the same part after their first argument, and do not have one fixity. The error's place is the part.
    FirstPartSharedButNotAFixity = "first-name-part-shared-but-not-a-fixity" {
        /// the first of those that share the part, in the order in which they are tried
        first: Box<OperatorInScope>,
        /// the first of the others whose fixity is another
        other: Box<OperatorInScope>,
    },
    /// Two prefix operators begin with the same part, and do not have one level. The error's place is the part.
    FirstPartSharedButNotALevel = "first-name-part-shared-but-not-a-level" {
        first: Box<NamedItem>,
        first_level: u32,
        other: Box<NamedItem>,
        other_level: u32,
    },
    /// NO ERROR, BUT A NOTE ON A DECLARATION THAT WAS NOT CHECKED (`ScopeErrorKind::NotChecked`). An expression cannot be read, and in it a name is written as an operator
    /// that an `open` line which was refused would have brought, with its fixity. The place is that name's first part, or the whole section of it. (The session keeps such a note's words alone: a caller of the scope checker
    /// gets this.)
    OperatorOfARefusedOpen = "not-checked-for-an-operator-of-a-refused-open" { operator: NamedItem },
    /// A name is written as an operator, and needs a fixity for that, and none is in scope.
    NoFixityInScope = "operator-with-no-fixity-in-scope" {
        operator: NamedItem,
        could_be_declared: FixityCouldBeDeclared,
    },
    /// What stands left of an infix or a postfix operator is an application of an operator that binds looser than this one takes on its left. The error's place is this operator's first part, or the whole section of it.
    LeftBindsLooser = "expression-on-the-left-binds-looser" {
        /// the level of the loosest operator at the top of what stands on the left
        level_on_the_left: u32,
        /// this operator's fixity; a postfix operator counts as left-associative
        fixity: Fixity,
    },
    /// Two operators of one level stand side by side, and their associativity gives no reading. The error's place is the later one's first part, or the whole section of it.
    OneLevelSideBySide = "operators-of-one-level-side-by-side" {
        /// The fixity of the earlier one: the operator before this one in the same chain, or the one whose right operand this expression is. A prefix operator counts as right-associative there, a
        /// postfix one as left-associative.
        earlier: Fixity,
        later: Fixity,
    },
    /// No operator that begins with the part at the error's place is complete with the parts that follow.
    NoOperatorMatches = "no-operator-matches",
    /// Several operators are complete with the parts that were read, and what follows fits each. The error's place is their first part.
    AmbiguousOperator = "ambiguous-operator" { candidates: Vec<NamedItem> },
    /// A section leaves out a hole between two of its operator's parts. (`operator` is spelled with no escape.)
    SectionFillsAnInnerPlace = "section-fills-an-inner-place" { operator: NamedItem },
    /// `(x : A) × …` begins an operand of an operator that binds tighter than `×`.
    SigmaTypeAsATighterOperand = "sigma-type-as-an-operand-that-binds-tighter" {
        /// the least level that an operator may have at the top of this operand
        least_level: u64,
    },
    /// Something follows the body of `(x : A) × …` in the same expression. The error's place is what follows.
    SomethingAfterTheBodyOfASigmaType = "something-after-the-body-of-a-sigma-type",
    /// A prefix operator begins an operand of an operator that binds tighter than it.
    LooserPrefixAsAnOperand = "looser-prefix-operator-as-an-operand" {
        /// the first of the prefix operators that begin with the part
        operator: NamedItem,
        level: u32,
        /// the least level that an operator may have at the top of this operand
        least_level: u64,
    },
    /// A section whose first hole is left out begins an operand.
    SectionNeedsAnOperandOnItsLeft = "section-needs-an-operand-on-its-left" { operator: NamedItem },
    /// A section that takes an operand on its right alone begins an operand of an operator that binds tighter than it.
    LooserSectionAsAnOperand = "looser-section-as-an-operand" {
        operator: NamedItem,
        level: u32,
        /// the least level that an operator may have at the top of this operand
        least_level: u64,
    },
    /// `{x = e}` or `{ℓ}` begins an operand.
    BracesBeginAnOperand = "argument-in-braces-begins-an-operand",
    /// `[ φ ↦ u ]` begins an operand.
    RestrictionBeginsAnOperand = "restriction-begins-an-operand",
    /// A front end, a plug-in or a host, handed antt a string that is no name, or asked for a name at a place where it cannot be minted ([`crate::names::NotAName`],
    /// [`crate::names::NameRefused`]), and passed the refusal on as an error. The error's place is the one that the front end gave, or the text's start where that is no place of the text.
    NameRefused = "name-refused" { why: Box<WhyNoName> },
    /// A plug-in asked antt to read a term, or a stretch of antt text, at a place outside the use of syntax that it was called for. The numbers are bytes of the text. (Of a NAME asked for there:
    /// `name-refused`, in the form `outside-the-use-in-hand`, with the same numbers and the same sentence.) What `Plugin::build` returns at that place is
    /// blamed on the plug-in, in a sentence of antt's that quotes this one.
    OutsideTheUseInHand = "outside-the-use-in-hand" {
        start: u32,
        end: u32,
        /// where the use begins
        use_start: u32,
        /// where it ends
        use_end: u32,
    },
    /// A front end asked antt to read something, a term or a `use` line's tree or a stretch of antt text, at bytes that are no range of the text, or that do not start and end between
    /// characters. (The sentence speaks of a term whatever was to be read.)
    NoPlaceToReadATerm = "no-place-to-read-a-term" {
        start: u32,
        end: u32,
        /// It was asked through `Entry::term` or `Filling::term`: the error stands at no place, and the sentence says whose bug it is. Else through one of the other calls that take a place
        /// (`Scope::term` and `antt`, `FmtScope::term`, `plugin::use_tree_at` and its kin): the refusal is made AT those bytes, so that whoever hands it on sees them to be no place.
        of_a_module_that_is_built: bool,
    },
    /// A plug-in that says where a use of its syntax ends asked antt to read antt text from a byte that is no place in the body (`LexScope::antt`). This is what the plug-in is handed: the
    /// error that the text's author sees is `plug-in-says-wrongly-where-a-use-ends`.
    AskedToReadFromNoPlaceInTheBody = "asked-to-read-from-no-place-in-the-body" { from: usize },
    /// A front end asked antt to read a term into a group that a builder of another entry made.
    TermIntoAGroupOfAnotherEntry = "term-into-a-group-of-another-entry",
    /// A term is to be read under a front end's list of instances, and has an implicit binder among those that it begins with.
    InstancesAroundImplicitBinders = "instances-around-implicit-binders" {
        /// what the term leaves out, if it does
        left_out: Option<NamedItem>,
        /// the term calls a tactic; with neither, the front end asks for the list whatever the term is
        calls: bool,
    },
    /// The scope that a front end gives with a term opens a value that no `open` submitted to the entry has shown to be of that record.
    ScopeOpensWhatNoOpenHasShown = "scope-opens-what-no-open-has-shown",
    /// A term that a front end hands over names a tactic that the front end refuses there.
    TacticThatTheFrontEndRefuses = "tactic-that-the-front-end-refuses" { tactic: NamedItem },
    /// What `unfolding K = (f, g)` declares is named in a term or in a tactic's list.
    BundleAsATerm = "bundle-as-a-term" { bundle: NamedItem },
    /// The words that a front end gives as a comment on a group hold a character that no text of antt's may hold.
    CommentThatNoPrintCouldHold = "comment-that-no-print-could-hold" {
        /// which character, and why it is refused
        why: Box<NotYet>,
    },
    /// A plug-in put another group in the place of the one that antt lent it, and then asked antt to read a term.
    PlugInSwappedTheGroup = "plug-in-swapped-the-group" {
        /// as it describes itself
        plugin: Box<NamedItem>,
    },
    /// In a `use` line that a front end has antt read for it, a glob is given another name by `as`. The error's place is that name.
    GlobWithAnAlias = "glob-with-an-alias",
    /// An import line that a front end hands over gives a module something other than numbers as levels.
    MoreThanNumbersOnAHostsLine = "more-than-numbers-on-a-hosts-line",
    /// A plug-in says that it fills a module with groups, and does not implement `Plugin::fill`.
    PlugInDoesNotFill = "plug-in-does-not-fill" {
        module: Box<NamedModule>,
        /// as it describes itself
        plugin: Box<NamedItem>,
    },
    /// A level parameter is named `+`, `⊔` or `≥`, which are the signs of level expressions.
    SignOfLevelsAsALevelParameter = "sign-of-levels-as-a-level-parameter" { name: Quoted },
    /// The bound of a level parameter holds a blank, or is larger than a level may be written.
    BoundOfALevelParameter = "bound-of-a-level-parameter" { name: NamedItem },
    /// The body of `shown`, a `pub` definition that other modules can unfold, of another function of its `mutual` block, or of a `pub` definition that its line opens, names private things that do not unfold there. A print of it in
    /// another module would hold names which that module cannot write. The error's place is the first such name in the text, or the name that led to it. `private`:
    /// the things, each once; of a `mutual` block, those that count for one `pub` member. A private constructor is told as its type.
    PrivateInAShownBody = "private-name-in-a-body-that-other-modules-can-unfold" {
        private: Vec<ShownItem>,
        shown: Box<ShownDefinition>,
        /// the sentence offers to mark each of `private` `abbrev`: each is a definition of this file with no `unfolding` line, in no block, and no axiom
        may_be_abbreviations: bool,
        /// the sentence offers the `unfolding` line of `shown`, or of its block: each of `private` has a body, and `shown` is `unfoldable` or has a line already (a line would seal an
        /// `abbrev` that has none)
        may_go_on_the_line: bool,
        /// what the bodies of `private` lead to that is private too
        behind: Vec<ShownItem>,
        /// what their signatures lead to
        in_signatures: Vec<ShownItem>,
    },
    /// An `unfold … in` in such a body opens definitions that the `unfolding` line of `shown` does not name. antt turns each `unfold … in` into a constant, which other modules would meet
    /// stuck, and no text can write its name. It is not refused if each such constant is a field of the body whose type has one element at most. The error's place is the first such definition's name after `unfold`, or the name that led to it. `opened`: the
    /// definitions, each once, private or not; of a `mutual` block, those that count for one `pub` member.
    UnfoldInAShownBodyOpensMoreThanTheLine = "unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line" {
        opened: Vec<ShownItem>,
        shown: Box<ShownDefinition>,
    },
    /// The signature of `declared`, which is `pub`, names private things. The error's place is the first such name, or the name that led to it. `private`: the things,
    /// each once. Where a private type of the same `mutual` block is named, that type alone, which is then the place. `declared` is held by its spelling alone: it is being declared,
    /// so it is no item yet.
    PrivateInAPublicSignature = "private-name-in-a-pub-signature" {
        private: Vec<ShownItem>,
        declared: NamedItem,
        /// the sentence offers to mark each of `private` `abbrev`: each is a definition of this file with no `unfolding` line, in no block, and no axiom
        may_be_abbreviations: bool,
        /// what the signatures of `private` lead to that is private too
        in_signatures: Vec<ShownItem>,
        /// it stands in a named block that is not `pub`, or in one inside it
        in_a_private_block: bool,
    },
}
}

shaped! {
/// A dotted name `before.last`, where nothing that has members is named `before`. The three names are the author's text as it is written, `«` and `»` and all: it may be no qualified name at all, as
/// `λx.x` is none.
pub struct NothingBeforeTheDot {
    /// the whole of it
    pub name: NamedItem,
    /// what stands before its last dot
    pub before: NamedItem,
    /// what stands behind that dot
    pub last: NamedItem,
    /// how the sentence goes on
    pub further: FurtherOfADottedName,
}
}

shaped! {
/// A dotted name that begins with a module's whole path, whose first name a declaration of the file hides. `name`, `first` and `rest` are the author's text as it is written.
pub struct HidesALibrary {
    /// the whole of it
    pub name: NamedItem,
    /// its first name: the declaration's, and the library's
    pub first: NamedItem,
    /// the module whose whole path it begins with
    pub module: NamedModule,
    /// what stands behind that path
    pub rest: NamedItem,
    pub write: PastWhatHidesIt,
}
}

shaped! {
/// How an item of a module is written where the first name of the module's whole path is hidden.
pub enum PastWhatHidesIt {
    /// by a name under which a line has brought the module in, and which is not hidden too
    ByTheNameOfTheModule { name: NamedItem },
    /// once this line is added, which brings the module in as `X`: that stands for a name that is free there
    AddALine { add: Box<crate::message::Import> },
}
}

shaped! {
/// What else is known of a dotted name `before.last`, where nothing that has members is named `before`.
pub enum FurtherOfADottedName {
    /// `before` may be meant for the whole path of a module: the sentence advises on that
    MayBeAWholePath { path: Box<WholePath> },
    /// `before` is the last name of a module that a `use` line of the file names, and that has `last` as this file sees it
    LastNameOfAModule {
        module: NamedModule,
        write: ThroughTheModule,
    },
    /// `through`, a module that a `use` line of the file names, has a module `before` in its table, which has `last`: the line `add` brings it
    AModuleOfANamedModule {
        through: NamedModule,
        add: Box<crate::message::Import>,
    },
    /// `before` opens a binder in another language, as `λx` does in `λx.x`: antt's way of it is told (`crate::habits::way_of_an_opener`)
    AnOpenerOfAnotherLanguage,
    /// nothing: the sentence recalls that a binder's dot is followed by a space
    PerhapsABindersDot,
    /// the first name is a hole or a blank, which has no type to project from
    AHoleOrABlank,
    /// the first name, `part`, is the last part of an operator in scope; `rest` follows its dot
    EndsAnOperator { part: NamedItem, rest: NamedItem },
    /// the first name, `field`, is a field that a `*` brings, which yields to the library or module of that name; `rest` follows its dot
    AFieldOfAStar { field: NamedItem, rest: NamedItem },
}
}

shaped! {
/// One way to write an item of a module that a `use` line of the file names, and whose table of exports has that item.
pub enum ThroughTheModule {
    /// by the name under which a line brings the module in
    BroughtInAs { name: NamedItem },
    /// by the module's whole path, which needs no new line
    ByItsWholePath,
    /// by the module's last name, once this line is added. What stands further down the file is not known, so the line is told with its condition.
    AddALine { add: Box<crate::message::Import> },
}
}

shaped! {
/// What is told of a dotted name `path.item` where `path` may be meant for the whole path of a module that is not to be had, or is that of the module at hand. It is advice: it stands behind
/// what was found.
pub enum WholePath {
    /// `path` is the path of the module at hand, in a term that a front end hands over: such a term names only the modules that its import lines name
    OfTheModuleAtHand {
        item: NamedItem,
        /// another thing of that name hides the item where the term stands: a variable, a `where`-bound function, a name that an `open` line brings
        hidden: bool,
    },
    /// the loader found the path in the text, and could not fetch a module on the way, or this file may not name it
    AModuleBarsIt { bars: Box<crate::message::NotHad> },
    /// no module is found by it
    OfNoModule { path: NamedItem },
    /// in a text that a front end hands over: a line has to name the module
    WantsALine {
        path: NamedItem,
        item: NamedItem,
        /// the line. Where `last_name_is_taken`, it brings the module in as `X`, which stands for a name that is free there
        add: Box<crate::message::Import>,
        /// the last name of `path`, under which the line would bring the module in
        last_name: NamedItem,
        /// that name means something else where the term stands
        last_name_is_taken: bool,
        /// the first name of `path` is also its last, as in `a.a`: once the line brings that name in, the path as it stands no longer reads
        first_name_is_the_last: bool,
    },
}
}

impl Worded for WholePath {
    fn word(&self, to: &mut Wording) {
        match self {
            WholePath::OfTheModuleAtHand { item, hidden } => {
                to.words("this module's own path cannot stand in a term: ");
                ticked(to, item);
                to.words(" is declared in this module");
                match hidden {
                    true => {
                        to.words(", but here another ");
                        ticked(to, item);
                        to.words(" hides it (a variable, a `where`-bound function or a name that an `open` line brings): give that one another name, and write ");
                    }
                    false => {
                        to.words(": write ");
                    }
                }
                ticked(to, item);
            }
            WholePath::AModuleBarsIt { bars } => {
                to.not_had(bars);
            }
            WholePath::OfNoModule { path } => {
                to.words("no module is found by the path ");
                ticked(to, path);
                to.words(": a path begins with a `mod` child of this module, with a module that a `use` line brings, or with the name of this file's library or of a library that it declares as a dependency, and goes down by `mod` lines");
            }
            WholePath::WantsALine {
                path,
                item,
                add,
                last_name,
                last_name_is_taken,
                first_name_is_the_last,
            } => {
                to.words("if ");
                ticked(to, path);
                to.words(" is a module, or a record or data type in one, its whole path can stand in a term only if a `use` line of this file names the module");
                if *last_name_is_taken {
                    to.words("; ");
                    ticked(to, last_name);
                    to.words(" means something else here, so choose a name that is free here, say `X`: add `")
                        .import(add)
                        .words("`, and write `X.")
                        .name(item)
                        .words("` or the path as it stands");
                    return;
                }
                to.words(": add `")
                    .import(add)
                    .words("`, and write `")
                    .name(last_name)
                    .words(".")
                    .name(item)
                    .words("`");
                if !first_name_is_the_last {
                    to.words(" or the path as it stands");
                }
            }
        }
    }
}

shaped! {
/// An item that a refusal of the rule on what other modules may see lists, with the definition through which they would meet it.
pub struct ShownItem {
    /// the item. (A private type of the `mutual` block that is being declared is held by its spelling alone: it is no item yet.)
    pub item: NamedItem,
    /// the definition in whose body `item` stands, where the refused text does not name `item` itself: other modules can unfold that definition, so they see its body too. (Another function
    /// of the refused definition's own `mutual` block is none.)
    pub through: Option<NamedItem>,
}
}

shaped! {
/// A `pub` definition whose body other modules can come to see.
pub struct ShownDefinition {
    /// by its spelling alone: it is being declared, so it is no item yet
    pub name: NamedItem,
    pub marks: MarksThatShow,
    /// it stands in a `mutual` block, which carries the marks and the `unfolding` line
    pub in_a_block: bool,
}
}

shaped! {
/// Why a name in a pattern is no constructor.
pub enum NoConstructor {
    /// it names something else
    SomethingElseHasTheName,
    /// it names a definition that is not marked `pattern`
    ADefinitionHasTheName,
    /// a module that a `use` line names has a constructor of that name
    AModuleHasOne { not_brought: NotBrought },
    /// a named block has a constructor of that name
    ABlockHasOne { in_it: Box<InABlock> },
    /// nothing in scope has the name
    NoneInScope,
}
}

shaped! {
/// A name of a named block that the place does not stand in.
pub struct InABlock {
    /// the block's path from the place
    pub block: NamedItem,
    /// the block of the file at which that path begins; none: it is another file's
    pub begins_at: Option<NamedItem>,
    /// the line at which that block was last opened again
    pub part_at: Option<u64>,
    /// it is opened again below, and cannot be applied till then
    pub goes_on: bool,
    pub name: NamedItem,
    /// the text has a part of that name
    pub by_a_part: bool,
    /// the line that brings it; none if it, or a block on the way, lacks `pub`
    pub add: Option<crate::message::Import>,
    /// at the place it takes parameters of the block
    pub takes_parameters: bool,
}
}

impl InABlock {
    /// From the colon that follows "in scope".
    fn word(&self, to: &mut Wording) {
        let (block, name) = (&self.block, &self.name);
        let behind =
            |to: &mut Wording| _ = to.words("`").name(block).words(".").name(name).words("`");
        to.words(": the block `").name(block).words("` has ");
        match self.by_a_part {
            true => ticked(to, name),
            false => _ = to.words("it"),
        }
        let Some(add) = &self.add else {
            to.words(", and does not show it here; mark its declaration or `use` line `pub`");
            if let Some(first) = self.begins_at.as_ref().filter(|it| *it != block) {
                to.words(", and each block on the way inside ");
                ticked(to, first);
            }
            to.words(", then write ");
            return behind(to);
        };
        to.words("; ");
        if !self.by_a_part {
            to.words("write ");
            behind(to);
            to.words(", or ");
        }
        to.words("add the line `").import(add).words("`");
        if let Some(first) = &self.begins_at {
            ticked(to.words(" below "), first);
        }
        if let Some(line) = self.part_at {
            to.words("'s part at line ").number(line);
        }
        if self.takes_parameters && self.goes_on {
            to.words(" (here it takes the block's parameters first)");
        } else if self.takes_parameters {
            to.words(" (here it takes the block's parameters first; `from ");
            to.name(block)
                .words(" t use ")
                .name_in_a_list(name)
                .words("` gives them)");
        }
    }
}

shaped! {
/// A constructor of a module that a `use` line of the file names, and that no line brings in.
pub struct NotBrought {
    /// the line that would bring it
    pub add: crate::message::Import,
    /// the module, as the file names it; of several, the first in the alphabet
    pub module: NamedItem,
}
}

impl NotBrought {
    /// From the colon that follows "in scope" to the comma after "names".
    fn add_it(&self, to: &mut Wording) {
        let NotBrought { add, module } = self;
        to.words(": add `")
            .import(add)
            .words("` (module `")
            .name(module)
            .words("`, which a ")
            .notion(crate::message::Notion::IMPORT_LINE)
            .words(" of this file names, ");
    }
}

shaped! {
/// What an item is behind which a member was looked for.
pub enum OwnerOfMembers {
    /// a record, whose members are its fields
    Record,
    /// a data type, whose members are its constructors and what is derived for it
    DataType {
        constructors: Vec<NamedItem>,
        /// the member is spelled like something that is derived, so the sentence tells the derived names too
        like_a_derived_name: bool,
    },
    /// a definition with no members
    Definition,
    /// anything else
    SomethingElse,
}
}

shaped! {
/// Why a module's own path does not name something.
pub enum NotDeclaredSoFar {
    /// it is being declared where the path stands
    BeingDeclared,
    /// the module brings it in
    BroughtIn,
    /// it is a part of an operator that is declared above
    PartOf { operator: Box<NamedItem> },
    /// nothing of that name is declared above
    NothingAbove,
}
}

shaped! {
/// The marks by which other modules can unfold a definition.
pub enum MarksThatShow {
    /// `abbrev`
    Abbrev,
    /// `unfoldable`
    Unfoldable,
    /// `unfoldable abbrev`, which has an `unfolding` line
    Both,
    /// none: it is `pub unfolding K = (f, g)`
    Bundle,
}
}

shaped! {
/// An operator, and the fixity that is in scope for it where it is written.
pub struct OperatorInScope {
    /// the operator, by its spelling
    pub operator: NamedItem,
    /// its fixity there; none, where none is in scope for it
    pub fixity: Option<Fixity>,
}
}

shaped! {
/// Where a fixity could be declared for an operator that has none in scope (`fixity::Declarable`).
pub enum FixityCouldBeDeclared {
    /// nowhere: the name is bound by a λ, a Π or `×`, a pattern, a `let`, a case, or a parameter of a `data` or `record` declaration
    Nowhere,
    /// the name is a parameter of a `mod _` block: in that block
    InItsModuleBlock,
    /// the name is a field, used inside its record's body: among the fields
    AmongTheFields,
    /// this file declares the name: in the block that declares it
    WhereItIsDeclared,
    /// the name is imported: only in the module that declares it
    InTheModuleThatDeclaresIt,
    /// an `open` line brought the name: in the block in which that line stands
    InTheBlockOfTheOpenLine,
}
}

shaped! {
/// What the scope checker puts after what the operator parser has found: a likely cause. (An entry of the message's additions: [`crate::matter::Added::NotedByTheScopeChecker`]. Where the text may have been
/// meant as a section, the note is the parser's `SlipOfForm`.)
pub enum Note {
    /// After [`Finding::PartCannotStandHere`] inside a λ, a `let` or a `do` block that ends an expression: the part may go on with an operator that was begun left of that.
    ATailReachesAsFarRightAsItCan,
    /// After [`Finding::PartExpectedToContinue`] at the end of an expression behind which an arrow stands: the parser cuts a text at an arrow before the operators are resolved.
    CutByAnArrow {
        /// the finding's `begun`
        operators: Vec<NamedItem>,
    },
    /// After [`Finding::NotInScope`] in a tuple: a λ or `let` that ends an earlier component binds that name.
    ACommaEndsABinder,
    /// After [`Finding::NotInScope`] in the type of a `let` that binds that name: a clause under a signature may have been read as a part of the type.
    ALetHasNoClauses,
    /// After [`Finding::NotInScope`] at a bracket or a comma: a list asks for that name.
    AListAsksForIt,
    /// After [`Finding::OperandMissingBeforeAPart`], [`Finding::OperandMissingAtTheEnd`] or [`Finding::BracesBeginAnOperand`]: a name of the part's spelling is in scope.
    ThePartHidesAName {
        /// that name, as a text writes it; with its whole name where it is one item's
        name: NamedItem,
    },
    /// After [`Finding::PartExpectedToContinue`] in a statement of a `do` block: the next statement begins with that part.
    ThePartBeginsAStatement,
}
}

shaped! {
/// How far antt had read one leaf of a `use` line when it found something: what the line says, and where the walk down the leaf's path stood.
pub struct Leaf {
    /// The module that the line takes the leaf from: the part of the path that the loader found as a module. It was had, so it has a whole name. Spelled as the line names it, without
    /// the `package.` that a text may have in front.
    pub taken_from: NamedModule,
    /// what the line writes behind that, which may go on through rows: `Nat.add` in `from lib use Nat.add`. It has no whole name: see `name`.
    pub path: NamedItem,
    /// `as …`
    pub renamed: Option<NamedItem>,
    /// the line is marked `pub`
    pub public: bool,
    /// the line is marked `unfoldable`
    pub unfoldable: bool,
    /// the leaf is marked `syntax`
    pub syntax: bool,
    /// what the leaf is to bring, where its form says so: that of `use a.b` brings a module; one in a list, and an item of a
    /// line that came with a host's term, an item. `None`: whatever the table has under the name
    pub to_bring: Option<ToBring>,
    pub came: Came,
    /// Where the line names its module. Of a line that a host gave: the place that the host gave for the module's name, or else for the line, by which the host knows which of its lines
    /// it is.
    pub module_at: crate::span::Span,
    /// The module whose table the walk had come to: `taken_from`, or one that it reached from there through rows that denote modules. It has a whole name, and is spelled by it, with any escape that it needs.
    pub stood_in: NamedModule,
    /// The name at which the walk stood: the step of `path` that this table was asked for. Or, once the path has gone on behind an item of the table to a member of it that was found
    /// (`s` in `use L.A.N.s`), that member. Where one row that denotes an item answers to it, it is that item, with its whole name and its module. BUT
    /// FOR ONE CASE, in which both are `None`: the line came with a host's term, and the item is declared in a module that is not among the lines that the host's
    /// entry was opened with. There the scope checker is not told which module a file is. So it is with every item that a finding at such a line holds.
    pub name: NamedItem,
}
}

shaped! {
/// A declaration that cannot stand in a `mutual` block.
pub enum NotInAMutualBlock {
    /// an `open` line
    Open,
    /// a `use` line
    Use,
    /// a `ruleset`
    Ruleset,
    /// `unfolding K = (f, g)`
    Bundle,
    /// a `record` declaration
    Record,
    /// another `mutual` block
    Mutual,
    /// a `mod _` block
    Module,
}
}

shaped! {
/// A name that nothing binds, and what antt knows of why: the clause "`x` is not in scope …".
pub struct NotInScope {
    /// the name, with its escape if it needs one
    pub name: NamedItem,
    pub why: Unbound,
    /// something else has the spelling of the name that is being declared, and is not meant in silence: one more sentence says whose it is and how to mean it
    pub also: Option<NotMeantEither>,
    /// the name is the word of an option of this tactic's call, and the option wants a numeral after it: a remark says so
    pub option_of: Option<NamedItem>,
    /// what the name may have been meant to be: advice that may not bear on what was found
    pub guess: Option<Guess>,
}
}

shaped! {
/// Why nothing binds a name, as far as antt can tell. Each is a fact about what is declared, brought in or at hand, and no guess at a spelling.
pub enum Unbound {
    /// nothing more is known
    NothingMoreIsKnown,
    /// it is the record whose fields are being read
    InItsOwnFields { record: NamedItem },
    /// it is what is being declared, or a name part of that, and stands in a part of the declaration that comes before the name is in scope
    InItsOwn {
        owner: NamedItem,
        part: OwnPart,
        /// the name is a name part of `owner`
        name_part: Option<NamePart>,
    },
    /// it is the function whose `where` block is being read, or another function of that one's `mutual` block, or a name part of such a function
    InAWhereBlock {
        function: NamedItem,
        whose: WhoseWhere,
        /// the name is a name part of `function`
        name_part: Option<NamePart>,
        /// it stands in a pattern, where nothing is called: the advice on how to pass the call is left out
        in_a_pattern: bool,
    },
    /// it stands after `unfold`, and is being declared there
    UnfoldedInItsOwnDeclaration,
    /// a `use` line brings it under another name
    BroughtUnderAnotherName {
        /// the module, as the file's line names it
        from: NamedItem,
        alias: NamedItem,
    },
    /// a module that a `use` line of the file names has it, and no line brings it
    AModuleHasIt {
        add: crate::message::Import,
        /// the path and arguments of a line whose list can take it; empty if `add` applies the module and no line does so
        group: NamedItem,
        module: NamedItem,
        /// the other such modules
        also: Vec<NamedItem>,
    },
    /// a named block has it, or an operator of which it is a name part
    ABlockHasIt { in_it: Box<InABlock> },
    /// the built-in axiom module has it, and is not open
    TheAxiomModuleHasIt { add: crate::message::Import },
    /// the module of a native extension that is enabled has it, and is not open
    ANativeModuleHasIt {
        module: NamedItem,
        add: crate::message::Import,
    },
    /// it is a name part of one operator that a module has which a `use` line names, and no line brings the operator
    NamePartOfAnOperatorNotBrought {
        name_part: NamePart,
        operator: NamedItem,
        module: NamedItem,
        add: crate::message::Import,
    },
    /// the signature of a function that is being defined binds it, and a signature's names do not reach the clauses
    BoundByTheSignature {
        function: NamedItem,
        remedy: HowToBind,
    },
    /// it is a placeholder with punctuation glued to it
    GluedPunctuation {
        /// what was read as one name, as the text has it
        written: NamedItem,
        /// the punctuation
        part: NamedItem,
    },
    /// it looks like an operator's name or a section with `_` for each hole, or like a part of such a name in scope
    UnderscoresForHoles { meant: NamedItem },
    /// the file declares it below
    DeclaredFurtherDown { line: u64 },
    /// a named block around declares it below, and something further out has the name too
    TakenByTheBlockFurtherDown { line: u64 },
    /// an `open` line further down, in a block that holds this use, brings it
    OpenedFurtherDown { line: u64 },
    /// a module has it, but the file's module has a child module of that name, so that no line can bring it under it
    AChildModuleIsSoNamed {
        /// the module that has it, as a line can write it
        of_module: NamedItem,
    },
    /// it is the label of a field above, whose line gives the later fields another name for it, `x as y : A`
    ALabelBeforeAs { binder: NamedItem },
    /// it names a module here, and no item
    AModule,
    /// it names a block here, which hides what has the name further out
    ABlockHidesIt {
        /// the whole path of that, if it needs no argument
        path: Option<NamedItem>,
    },
    /// it is a spelling from another language, or `arith`: antt's way of it is told (`crate::habits::way`)
    WrittenSoElsewhere {
        /// as the text has it; of a byte string, `b"a"`
        written: NamedItem,
    },
    /// it can be cut at parts of operators in scope so that each piece between is a numeral or a name in scope, and each end is that or empty; not at a dash between two declared names
    ReadAsOneName {
        /// the first of the parts
        part: NamedItem,
        /// it is cut at more than one part
        several: bool,
        /// the words, with spaces between them
        write: NamedItem,
    },
    /// it, or a name after it in a bracket that it begins, has a colon against it and is no name in scope: `(w x: A)`, `(x:A)`; or a binder in scope is it with a colon: `λ x: A. x`
    ColonSetTight { written: NamedItem },
    /// with the sign before it, it spells a part of an operator in scope: `≡ ⟨`
    SetApartFromItsOperator {
        /// that part
        write: NamedItem,
    },
    /// it begins with `⟨`, as an abstraction over dimensions does in antt's core text format
    TheCoreTextsAbstraction {
        dimension: NamedItem,
        /// another dimension's name, for the example
        next: NamedItem,
    },
    /// it stands before a numeral in a call of `tactic`, and is the word of another tactic's option
    NoOptionOfThisTactic {
        tactic: NamedItem,
        /// the words of the options that `tactic` has
        options: Vec<NamedItem>,
    },
    /// it is the first word of antt's mark for another module's private item, pasted back
    MarkOfAPrivateItem,
    /// it is the first word of antt's mark for an item that it found no way to write, pasted back
    MarkOfWhatIsOutOfReach,
    /// the front end that handed the term over binds it and refuses its use
    RefusedByTheHost {
        /// the number that the front end gave with it
        reason: u64,
    },
}
}

shaped! {
/// What else has the spelling of a name that the file is declaring, and is not meant where that name is refused.
pub enum NotMeantEither {
    /// a module that the file names
    AModule { name: NamedItem },
    /// an item that a `use` line or the prelude brings
    Brought {
        name: NamedItem,
        /// how to mean it: each qualified spelling under which the file can write it
        write: Vec<NamedItem>,
    },
    /// an item that a `use` line brings, whose module is brought in under that spelling too
    BroughtWithItsModuleSoNamed { name: NamedItem },
    /// an item that a `use` line brings, whose module has no name here
    BroughtWithoutItsModule { name: NamedItem },
    /// another item of the file
    AnotherOfTheFile { name: NamedItem },
    /// a constructor, or several, of data types that have a name here
    AConstructor {
        name: NamedItem,
        /// how to mean it: each behind its data type
        write: Vec<NamedItem>,
    },
}
}

shaped! {
/// A part of a declaration that is read before the declared name is in scope.
pub enum OwnPart {
    /// a definition's signature
    Signature,
    /// the parameters and the type of a `data` or `record` declaration
    Header,
    /// a constructor's type
    Type,
    /// a `ruleset`'s list
    List,
}
}

impl Copy for OwnPart {}

shaped! {
/// Whose `where` block hides a function.
pub enum WhoseWhere {
    /// the function's own
    ItsOwn,
    /// that of another function of its `mutual` block
    OfAFunctionOfItsMutualBlock,
}
}

shaped! {
/// What to do about a name that a signature binds, so that a clause can write it.
pub enum HowToBind {
    /// it is implicit, before every explicit argument: `f {bound = written} … = …`
    OnTheLeft {
        function: NamedItem,
        bound: NamedItem,
        written: NamedItem,
    },
    /// it is implicit, after an explicit argument
    AtItsPlaceAmongTheArguments {
        function: NamedItem,
        bound: NamedItem,
        written: NamedItem,
    },
    /// it is an explicit argument, or one whose label the left writes
    UseWhatTheLeftWrites,
}
}

shaped! {
/// What a name that is not in scope may have been meant to be.
pub enum Guess {
    /// it looks like a variable as a goal shows it, with a suffix
    FromAGoal {
        bound: NamedItem,
        function: NamedItem,
        remedy: HowToBind,
    },
    /// it looks so, but is another variable than the argument `bound`
    PassedOver {
        bound: NamedItem,
        function: NamedItem,
        written: NamedItem,
    },
    /// it looks so, and two variables are named `bound`; `nearer`: where the nearest is bound
    Hidden { bound: NamedItem, nearer: Place },
    /// it is a name or keyword of another language: antt's way of it is told (`crate::habits::way_of_a_name`)
    NamedSoElsewhere,
    /// the one name at hand that is strictly nearest (`crate::nearest`), or a path into a module, `Foo.a` for `Foo-a` or `Foo_a`
    DidYouMean {
        name: NamedItem,
        /// the line that would bring it, or its module, if a module has it which a line names
        add: Option<crate::message::Import>,
        /// the two differ only in a hole for a `_`
        marks: Option<WhichHasTheHole>,
    },
}
}

shaped! {
/// Of two names that differ only in a hole for a `_`.
pub enum WhichHasTheHole {
    /// the name that is meant
    ThatName,
    /// the name as written
    ThisName,
}
}

impl Worded for HowToBind {
    fn word(&self, to: &mut Wording) {
        let group = |to: &mut Wording, bound: &NamedItem, written: &NamedItem| {
            to.in_brackets_of(bound, |to| {
                to.name(bound).words(" = ").name(written);
            });
        };
        match self {
            HowToBind::OnTheLeft {
                function,
                bound,
                written,
            } => {
                to.words("bind it on the left of the clause, `")
                    .name(function)
                    .words(" ");
                group(to, bound, written);
                to.words(" … = …`");
            }
            HowToBind::AtItsPlaceAmongTheArguments {
                function,
                bound,
                written,
            } => {
                to.words("bind it on the left of the clause, at its place among the arguments, `")
                    .name(function)
                    .words(" … ");
                group(to, bound, written);
                to.words(" … = …`");
            }
            HowToBind::UseWhatTheLeftWrites => {
                to.words("use what the left of the clause writes for that argument");
            }
        }
    }
}

impl Worded for NotInScope {
    fn word(&self, to: &mut Wording) {
        let name = &self.name;
        match &self.why {
            Unbound::NothingMoreIsKnown => {
                to.words("`").name(name).words("` is not in scope");
            }
            Unbound::InItsOwnFields { record } => {
                to.words("`");
                to.name(record);
                to.words(
                    "` is not in scope in its own fields: records are not recursive (use `data`)",
                );
            }
            Unbound::InItsOwn {
                owner,
                part,
                name_part,
            } => {
                match name_part {
                    None => {
                        to.words("`");
                        to.name(owner);
                        to.words("` is not in scope in its own ");
                    }
                    Some(name_part) => {
                        to.words("`");
                        to.name_part(name_part);
                        to.words("` is a name part of `");
                        to.name(owner);
                        to.words("`, which is not in scope in its own ");
                    }
                }
                to.words(match part {
                    OwnPart::Signature => "signature",
                    OwnPart::Header => "header",
                    OwnPart::Type => "type",
                    OwnPart::List => "list",
                });
            }
            Unbound::InAWhereBlock {
                function,
                whose,
                name_part,
                in_a_pattern,
            } => {
                match name_part {
                    None => {
                        to.words("`");
                        to.name(function);
                        to.words("` is not in scope ");
                    }
                    Some(name_part) => {
                        to.words("`");
                        to.name_part(name_part);
                        to.words("` is a name part of `");
                        to.name(function);
                        to.words("`, which is not in scope ");
                    }
                }
                to.words(match whose {
                    WhoseWhere::ItsOwn => "inside its own `where` block",
                    WhoseWhere::OfAFunctionOfItsMutualBlock => {
                        "inside a `where` block of a function of its `mutual` block"
                    }
                });
                if !in_a_pattern {
                    to.words(": a `where`-bound function is lifted out of the clause as a definition of its own over the clause's variables, so it cannot use `");
                    to.name(function);
                    to.words("`. Make the call of `");
                    to.name(function);
                    to.words("` in the clause's own right-hand side and pass it to the `where`-bound function as an argument. Pass a function (`λ k. …` round the call) if the `where`-bound function varies an argument of the call, or needs the call in some of its clauses only");
                }
            }
            Unbound::BroughtUnderAnotherName { from, alias } => {
                to.words("`");
                to.name(name);
                to.words("` is not in scope; this file brings it in from `");
                to.name(from);
                to.words("` as `");
                to.name(alias);
                to.words("`: write `");
                to.name(alias);
                to.words("`");
            }
            Unbound::AModuleHasIt {
                add,
                group,
                module,
                also,
            } => {
                to.words("`");
                to.name(name);
                to.words("` is not in scope: add `");
                to.import(add);
                if add.path.ends_with("…)") {
                    to.words("`, with the module's arguments in place of `…` (module `");
                } else if group.spelled().is_empty() {
                    to.words("` (module `");
                } else {
                    to.words("`, or add `");
                    to.name_in_a_list(name);
                    to.words("` to a list of names from `");
                    to.name(group);
                    to.words("` that is there (module `");
                }
                to.name(module);
                to.words("`");
                if !also.is_empty() {
                    to.words(" (also `")
                        .list(also, "`, `", |to, module| {
                            to.name(module);
                        })
                        .words("`)");
                }
                to.words(", which a ")
                    .notion(Notion::IMPORT_LINE)
                    .words(" of this file names, has it, but no line brings it in)");
            }
            Unbound::ABlockHasIt { in_it } => {
                to.words("`").name(name).words("` is not in scope");
                in_it.word(to);
            }
            Unbound::TheAxiomModuleHasIt { add } => {
                to.words("`");
                to.name(name);
                to.words("` is not in scope: the built-in module `");
                to.words(crate::session::AXIOM_MODULE_NAME);
                to.words("` has it but is not open — add `");
                to.import(add).words("` at the top of the file");
            }
            Unbound::ANativeModuleHasIt { module, add } => {
                to.words("`");
                to.name(name);
                to.words("` is not in scope: the native extension's module `");
                to.name(module);
                to.words("` has it but is not open — add `");
                to.import(add).words("` at the top of the file");
            }
            Unbound::NamePartOfAnOperatorNotBrought {
                name_part,
                operator,
                module,
                add,
            } => {
                to.words("`");
                to.name_part(name_part);
                to.words("` is not in scope; it is a name part of the operator `");
                to.name(operator);
                to.words("`, which module `");
                to.name(module);
                to.words("` has but no ");
                to.notion(Notion::IMPORT_LINE)
                    .words(" brings in: add `")
                    .import(add)
                    .words("`");
            }
            Unbound::BoundByTheSignature { function, remedy } => {
                to.words("`");
                to.name(name);
                to.words("` is not in scope: `");
                to.name(function);
                to.words(
                    "`'s signature binds it, but a signature's names do not reach the clauses; ",
                );
                remedy.word(to);
            }
            Unbound::GluedPunctuation { written, part } => {
                to.words("`");
                to.name(written);
                to.words("` is not in scope: it was read as one name; to write `");
                to.name(part);
                to.words("` itself beside a `_`, put a space between them");
            }
            Unbound::UnderscoresForHoles { meant } => {
                to.words("`").name(name).words("` is not in scope: ");
                to.words("an operator's argument places are written `◌`, as in `");
                to.name(meant).words("`");
            }
            Unbound::ALabelBeforeAs { binder } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": it is a field's label, and the later fields call that field `")
                    .name(binder)
                    .words("`, the name behind its `as`");
            }
            Unbound::DeclaredFurtherDown { line } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": the file declares it further down, at line ");
                to.number(*line);
                to.words(
                    ", and a declaration sees only what stands above it or in its `mutual` block",
                );
            }
            Unbound::TakenByTheBlockFurtherDown { line } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": this block declares its own further down, at line ");
                to.number(*line);
                to.words(", so the name can't mean the outer one here. Write that one's whole path, or rename one of the two");
            }
            Unbound::UnfoldedInItsOwnDeclaration => {
                to.words("`").name(name);
                to.words(
                    "` is being declared here, and `unfold` opens only what is declared above",
                );
            }
            Unbound::OpenedFurtherDown { line } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": an `open` or `use` line brings it further down, at line ");
                to.number(*line);
                to.words(", and its names hold from that line on");
            }
            Unbound::RefusedByTheHost { .. } => {
                to.words("`").name(name);
                to.words("` can't be used here because the program that handed this term to antt refuses it");
            }
            Unbound::ABlockHidesIt { path } => {
                to.words("`").name(name).words(
                    "` is not in scope as a term: it is a block here, which hides the outer one; ",
                );
                if let Some(path) = path {
                    to.words("write `").name(path).words("` for that, or ");
                }
                to.words("rename the block");
            }
            Unbound::AModule => {
                to.words("`").name(name).words("` is not in scope");
                to.words(" as a term: it is a module. Write `").name(name);
                to.words(".x` for an item `x` of it, or bring that item in by a ");
                to.notion(Notion::IMPORT_LINE);
            }
            Unbound::AChildModuleIsSoNamed { of_module } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": this module has a child module `");
                to.name(name);
                to.words("`, so no ");
                to.notion(Notion::IMPORT_LINE);
                to.words(" can bring the `");
                to.name(name);
                to.words("` of module `");
                to.name(of_module);
                to.words("` under that name. Write `");
                to.name(of_module);
                to.words(".");
                to.name(name);
                to.words("`, or bring it in `as` another name");
            }
            Unbound::WrittenSoElsewhere { written } => {
                to.words("`").name(name).words("` is not in scope");
                to.words("; ")
                    .words(crate::habits::way(written.spelled()).unwrap_or_default());
            }
            Unbound::ReadAsOneName {
                part,
                several,
                write,
            } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": it was read as one name; if the ");
                match several {
                    true => to.words("signs in it are the operators in scope, write `"),
                    false => (to.words("`").name(part))
                        .words("` in it belongs to the operator in scope, write `"),
                };
                to.name(write);
                to.words("`");
            }
            Unbound::ColonSetTight { written } => {
                to.words("`").name(name).words("` is not in scope: ");
                to.words("the `:` was read as a part of `").name(written);
                to.words("`; put a space on each side of it, `(x : A)`");
            }
            Unbound::SetApartFromItsOperator { write } => {
                to.words("`").name(name).words("` is not in scope: ");
                to.words("if it belongs to the operator in scope, write `");
                to.name(write).words("` with no space");
            }
            Unbound::TheCoreTextsAbstraction { dimension, next } => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": `⟨");
                to.name(dimension);
                to.words("⟩ t` and `⟨");
                to.name(dimension);
                to.words(" ");
                to.name(next);
                to.words("⟩ t` are how antt's core text format writes an abstraction over dimensions; in a source file they are `λ ");
                to.name(dimension);
                to.words(". t` and `λ ");
                to.name(dimension);
                to.words(" ");
                to.name(next);
                to.words(". t`");
            }
            Unbound::NoOptionOfThisTactic { tactic, options } => {
                to.words("`").name(name).words("` is not in scope, and `");
                to.name(tactic).words("` has no option of that name");
                for (i, option) in options.iter().enumerate() {
                    to.words(if i == 0 { ", only `" } else { ", `" });
                    to.name(option).words("`");
                }
                to.words(": take it out, with its number");
            }
            Unbound::MarkOfAPrivateItem => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": `‹private a.b.f›` is how antt prints an item that only the module `a.b` and the modules below it can name, and it cannot be pasted back; to name the item here, mark it `pub` where its module declares it.");
            }
            Unbound::MarkOfWhatIsOutOfReach => {
                to.words("`").name(name).words("` is not in scope");
                to.words(": `‹out of reach a.b.f›` is antt's mark for an item that it found no way to write; write `M.f` for a module `M` that passes it on, or declare the library `a` as a dependency of this library, or mark `pub` the `mod` line on the way to `a.b` that is not, or write `pub from a.b use f` in a module that this file can name (antt can miss a module that passes it on, if this file does not import that module)");
            }
        }
        match &self.also {
            None => {}
            Some(NotMeantEither::AModule { name }) => {
                to.words(". `");
                to.name(name);
                to.words("` also names a module here, which is not meant either: bring the module in `as` another name");
            }
            Some(NotMeantEither::Brought { name, write }) => {
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(" or the prelude also brings a `");
                to.name(name);
                to.words("`, which is not meant here either: to mean it, write ");
                to.list(write, " or ", ticked);
            }
            Some(NotMeantEither::BroughtWithItsModuleSoNamed { name }) => {
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(" also brings a `");
                to.name(name);
                to.words("`, which is not meant here either, and its module is brought in under `");
                to.name(name);
                to.words("` too: to mean it, bring the module in `as` another name and write it qualified by that");
            }
            Some(NotMeantEither::BroughtWithoutItsModule { name }) => {
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(" also brings a `");
                to.name(name);
                to.words("`, which is not meant here either: to mean it, write `");
                to.name_in_a_list(name);
                to.words(" as …` on that line in place of `");
                to.name(name)
                    .words("` and use the new name; or rename this one");
            }
            Some(NotMeantEither::AConstructor { name, write }) => {
                to.words(". To mean the constructor `").name(name);
                to.words("`, write ");
                to.list(write, " or ", ticked);
            }
            Some(NotMeantEither::AnotherOfTheFile { name }) => {
                to.words(". This file also has another `");
                to.name(name);
                to.words("`, which is not meant here either: rename one of the two");
            }
        }
        if let Some(tactic) = &self.option_of {
            to.words(". (As an option of `")
                .name(tactic)
                .words("`, `")
                .name(name)
                .words("` wants a numeral after it: `")
                .name(name)
                .words(" 7`.)");
        }
        match &self.guess {
            None => {}
            Some(Guess::FromAGoal {
                bound,
                function,
                remedy,
            }) => {
                to.advice_that_may_not_bear();
                to.words("if it is from a goal, it may be the `");
                to.name(bound);
                to.words("` that `");
                to.name(function);
                to.words("`'s signature binds, shown so because `");
                to.name(bound);
                to.words("` means something else there: ");
                remedy.word(to);
                to.words("; or it is one that a pattern or a λ passes over: name it there");
            }
            Some(Guess::PassedOver {
                bound,
                function,
                written,
            }) => {
                to.advice_that_may_not_bear();
                to.words("if it is from a goal, it is not the `")
                    .name(bound);
                to.words("` that `").name(function);
                to.words("`'s signature binds, but one that a pattern or a λ passes over; name it there, in place of its `_` or by its label, as in `{");
                to.name(bound).words(" = ").name(written).words("}`");
            }
            Some(Guess::Hidden { bound, nearer }) => {
                to.advice_that_may_not_bear();
                to.words("if it is from a goal, it may be an outer `")
                    .name(bound);
                to.words("` that a nearer one hides: bind the one at ");
                to.place(*nearer)
                    .words(" under another name, then read the goal again");
            }
            Some(Guess::NamedSoElsewhere) => {
                to.advice_that_may_not_bear()
                    .words("if no import is missing, ")
                    .words(crate::habits::way_of_a_name(name.spelled()).unwrap_or_default());
            }
            Some(Guess::DidYouMean {
                name: meant,
                add,
                marks,
            }) => {
                to.advice_that_may_not_bear()
                    .words("did you mean `")
                    .name(meant)
                    .words("`?");
                if let Some(add) = add {
                    to.words(" If so, add `").import(add).words("`");
                }
                if let Some(marks) = marks {
                    to.words(match add {
                        None => " ",
                        Some(_) => ". ",
                    });
                    match marks {
                        WhichHasTheHole::ThatName => {
                            to.words(
                                "An argument place is written `◌`: a `_` in a name marks nothing",
                            );
                        }
                        WhichHasTheHole::ThisName => {
                            to.words("A `◌` marks an argument place, so `");
                            to.name(name);
                            to.words("` is another name");
                        }
                    }
                }
            }
        }
    }
}

shaped! {
/// What would have to be marked `pub` for a member of a `pub` set.
pub enum ToMarkPublic {
    /// the member itself
    TheMember,
    /// the member is a constructor
    ItsDataType,
}
}

shaped! {
/// How a host gave a variable with a term.
pub enum HowAHostGaveAVariable {
    /// among the scope's `locals`
    LentAs,
    /// among the scope's `handed`, under a key
    HandedOverUnderTheKey,
}
}

shaped! {
/// A binder that joins the parameters of the enclosing `mod _` blocks in one telescope.
pub enum SharesTheTelescope {
    /// a parameter of a `mod _` block inside the other
    ParameterOfAnInnerBlock,
    /// a parameter of a data declaration
    ParameterOfADataDeclaration,
    /// a parameter of a record
    ParameterOfARecord,
    /// a field of a record
    FieldOfARecord,
}
}

shaped! {
/// Where names are bound together, so that they must differ.
pub enum BindsTogether {
    /// one λ
    Lambda,
    /// one pattern: a case's, or that of a `let`, be it a `do` statement's. (The pattern of a λ is told as [`BindsTogether::Lambda`], and that on the left of `←` as [`BindsTogether::Bind`].)
    Pattern,
    /// the left side of one `←`
    Bind,
    /// one telescope
    Telescope,
    /// one Σ binder
    SigmaBinder,
    /// a clause's left-hand side
    LeftHandSide,
    /// a record's fields
    Record,
}
}

shaped! {
/// A place that binds names and matches nothing.
pub enum OnlyBindsNames {
    /// the left side of `←`, where it is a bare name
    LeftOfABind,
    /// a component of a tuple pattern or of a record's pattern that only binds: a λ's, a `let`'s, or that on the left of `←`. (The words name the first two.)
    PatternOfALambdaOrALet,
    /// `(x → h)`
    HypothesisPattern,
}
}

shaped! {
/// What has made a name a row of a module's table: a line of the module's header, or a child that the library has.
pub enum MadeARow {
    /// a `use` line brings an item under it
    AUseLineBringsIt,
    /// a `pub` line passes on a constructor under it, and the name is wanted for a constructor
    APubUseLinePassesOnAConstructor,
    /// a `use` line brings a module under it
    AUseLineBringsAModuleUnderIt,
    /// a `mod` line of the text declares a child module of that name
    AModLineDeclaresAChild,
    /// the library has a child module of that name, which no `mod` line of the text declares: the host gives it
    TheLibraryHasAChild,
    /// a named block has it
    ANamedBlock,
}
}

shaped! {
/// What wants a name that is a row of the module's table already.
pub enum WantedFor {
    /// a declaration of the module's own: at its top, or in a `mod _` block at any depth. (One in a `where` block is not held to this.)
    ADeclaration,
    /// a `mod` line, for the child that it declares
    AModLine,
    /// a named block
    ANamedBlock,
    /// a `use` line, for the module that it brings
    AModuleBrought {
        /// the line under a name of the author's choice
        write: Box<crate::message::Import>,
    },
}
}

shaped! {
/// What a name is that is written behind the name of a record or a data type, and a dot.
pub enum WrittenLikeAMember {
    /// a constructor of the data type
    AConstructor,
    /// a field's projection function
    Generated,
    /// the name of a definition that antt derives for a data type, whether or not this type has it
    ADerivedName,
    /// nothing: there is no such member
    NoMember,
}
}

shaped! {
/// The word after which definitions are named that are to unfold.
pub enum UnfoldWord {
    /// an `unfolding` line
    Unfolding,
    /// `unfold … in`
    Unfold,
}
}

impl UnfoldWord {
    /// the word itself
    fn say(&self, to: &mut Wording) {
        to.words(match self {
            UnfoldWord::Unfolding => "unfolding",
            UnfoldWord::Unfold => "unfold",
        });
    }
}

shaped! {
/// What has members: a name can be written behind its name and a dot.
pub struct Owner {
    pub kind: OwnerKind,
    /// spelled as the text has it
    pub item: NamedItem,
}
}

shaped! {
/// The kinds of thing that have members.
pub enum OwnerKind {
    /// a record, whose members are its fields' projection functions
    Record,
    /// a data type, whose members are its constructors and what antt derives for it
    DataType,
}
}

shaped! {
/// What in a `do` block stands for an application of an operator.
pub enum WantsAnOperator {
    /// a nested action `(← e)`
    NestedAction,
    /// a statement that binds, `b ← e`
    Binding,
    /// an `e` with statements after it
    Sequence,
}
}

shaped! {
/// A word that says something of the bodies of a `mutual` block.
pub enum WordOfABody {
    /// `unfoldable`
    Unfoldable,
    /// `abbrev`
    Abbrev,
    /// the block's `unfolding` line
    Unfolding,
}
}

shaped! {
/// A mark that says something of a definition's body.
pub enum MarkOfABody {
    /// `unfoldable`
    Unfoldable,
    /// `abbrev`
    Abbrev,
}
}

shaped! {
/// A line, or a leaf of one, that brings a module in under a name.
pub struct ModuleBrought {
    /// the module, which was had: it has a whole name, and is spelled by it, with any escape that it needs
    pub module: NamedModule,
    /// the name that it is to get here
    pub under: NamedItem,
}
}

shaped! {
/// What a leaf is to bring, and nothing else.
pub enum ToBring {
    /// a module
    AModule,
    /// an item
    AnItem,
}
}

shaped! {
/// How antt came by a line that imports.
pub enum Came {
    /// it is a `use` line that stands in a text, or a leaf of a `use` tree that a host gives with a term (`session::entry::GuestUse`)
    Written,
    /// it is a `use` line of the module that a host gives as data (`session::entry::UseLine`): it makes a row of the module's table, as a written one does
    AsData,
}
}

shaped! {
/// The first name of a refused `use` path is no name that such a path can begin with, and a glob of the same header brings it.
pub struct BroughtByAGlobAlone {
    /// the glob's path, from a library's name on
    pub glob: NamedItem,
    /// the first name of the refused path
    pub first: NamedItem,
    /// how the path is to begin instead, as a line of this file writes it
    pub begin: NamedItem,
}
}

shaped! {
/// What to do about a leaf that is to bring an item and whose path ends at a module.
pub enum ToBringTheModule {
    /// The leaf is written: this line brings the module. `item`: the line for an item of the same name inside a child module; it is not checked that there is one.
    Write { write: Box<crate::message::Import>, item: Option<Box<crate::message::Import>> },
    /// the leaf came as data: it is to be given as `LeafForm::Module`
    GiveItAsAModule,
}
}

shaped! {
/// What antt knows besides of a name that a module does not offer.
pub enum Hint {
    /// the module has a row of that spelling, which this importer does not see
    PrivateTo { module: NamedModule },
    /// the module is a named block, which has a row of that spelling with no `pub`
    KeptByABlock,
    /// the module is a named block that is still open, and declares the name below
    FurtherDownInTheBlock { line: u64 },
    /// the module is a named block that is still open, and the name is being declared
    BeingDeclared,
    /// the module is `Prim`
    OfPrim { hint: PrimHint },
    /// a `use` line asks for a name of the prelude, or for a symbol of the syntax, as `×` by `◌×◌`
    BuiltIn { word: NamedItem },
    /// the path goes on behind `name`, which may be a file that no `mod` line of `module` declares
    NoModLine { module: NamedModule, name: NamedItem },
    /// the name that the module offers which is spelled most like the one written, or a path into a module below it, `Foo.a` for `Foo-a` or `Foo_a`
    DidYouMean { name: NamedItem },
    /// where none is spelled nearly like it: some of the names that the module offers which begin as the one written does, the most alike first
    BeginAlike { names: Vec<NamedItem> },
    /// it is a later part of an operator that was begun behind a module
    ALaterPart { part: NamedItem },
}
}

shaped! {
/// What is said of a name that `Prim` does not export.
pub enum PrimHint {
    /// it is `Axiom`, and a line brings the built-in axiom module in under `alias`, which may be `Axiom` itself
    AxiomIsBroughtInAs { alias: NamedItem },
    /// it is `Axiom`, and no line brings the built-in axiom module
    AxiomIsNotOpen { add: crate::message::Import },
    /// it is `Native`
    NoSuchExtension,
    /// the built-in axiom module exports it
    BelongsToTheAxiomModule {
        name: NamedItem,
        add: crate::message::Import,
    },
    /// nothing is known of it
    PrimIsThePrelude,
}
}

shaped! {
/// Two constructors that cannot be brought in under one name.
pub struct Clash {
    /// the one that an earlier line brought, spelled behind a name under which the file can write its module
    pub was: NamedItem,
    /// the one that this line brings, spelled so too
    pub is: NamedItem,
    /// the name that they would share
    pub under: NamedItem,
    pub why: WhyTheyClash,
}
}

shaped! {
/// Why two constructors cannot share a name.
pub enum WhyTheyClash {
    /// both are constructors of this data type
    OneType { data_type: NamedItem },
    /// they come with two fixities; `None`: with none declared
    Fixities {
        was: Option<Fixity>,
        is: Option<Fixity>,
    },
}
}

shaped! {
/// A fixity as it is declared.
pub struct Fixity {
    pub assoc: Assoc,
    pub level: u32,
}
}

shaped! {
/// How an operator associates.
pub enum Assoc {
    /// `infix`
    Non,
    /// `infixl`
    Left,
    /// `infixr`
    Right,
}
}

shaped! {
/// Why `head.member` at the end of a `use` path is no item.
pub enum NoItem {
    /// `head` is a data type, and `member` names a definition that antt derives wherever it is written
    Derived,
    /// `head` is a data type that has such a constructor, which the table does not have under that name
    ConstructorNotPassedOn,
    /// `head` is a data type
    NoConstructor,
    /// `head` is a record
    NoField,
    /// `head` is anything else
    NoMember,
}
}

impl Owner {
    /// "record `R`"
    fn say(&self, to: &mut Wording) {
        to.words(match self.kind {
            OwnerKind::Record => "record ",
            OwnerKind::DataType => "data type ",
        });
        ticked(to, &self.item);
    }
}

