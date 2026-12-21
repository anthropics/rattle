# The findings of the kind `Parse`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/parse.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `antt-text-never-ends` | `AnttTextNeverEnds` | A stretch of antt text inside a plug-in's syntax goes on to the end of the file. The error's place is where it begins. | `until: EndingToken` |
| `arrow-after-a-do-block` | `ArrowAfterADoBlock` | A `→` stands after a `do` block that ends a sequence. | none |
| `atomic-expression-wanted-here` | `AtomicExpressionWantedHere` | What stands where a keyword's form wants an atomic argument is a projection, a `×`, a Σ binder or a brace group. | none |
| `bind-of-a-do-block-binds-several` | `BindOfADoBlockBindsSeveral` | A typed binder before the `←` of a `do` block's line has two names or more. The error's place is the second. | none |
| `bind-of-a-do-block-matches` | `BindOfADoBlockMatches` | More than a binder stands before the `←` of a `do` block's line. The error's place is the `←`. | none |
| `block-comment-not-closed` | `BlockCommentNotClosed` | A block comment is opened and never closed. The error's place is its opener. | none |
| `brace-of-a-syntax-is-another-token` | `BraceOfASyntaxIsAnotherToken` | After the word of a syntax that opens with `{` stands `{-` or `{!`, which is one token. The error's place is that token. `comment`: it is `{-`, a comment's opener; else `{!`, a hole's. | `syntax: Box<ImportedSyntax>`; `comment: bool` |
| `brace-on-a-from-line` | `BraceOnAFromLine` | A brace stands in the list of a `from` line. | none |
| `bracket-of-antt-text-closed-by-another` | `BracketOfAnttTextClosedByAnother` | In a stretch of antt text inside a plug-in's syntax, a closer meets an open bracket of another kind. The error's place is that bracket. | `opener: Quoted`; `closer: Token`; `wanted: Token` |
| `bracket-of-antt-text-never-closed` | `BracketOfAnttTextNeverClosed` | A stretch of antt text inside a plug-in's syntax goes on to the end of the file with a bracket open. The error's place is the innermost. | `opener: Quoted`; `until: EndingToken` |
| `bundle-without-parentheses` | `BundleWithoutParentheses` | Several names follow `unfolding K =` with no parentheses around them. | none |
| `cannot-continue` | `CannotContinue` | On the line where a declaration or a statement begins, a token stands that cannot go on with it. | `found: Token`; `in_a_do_block: bool` |
| `closer-of-nothing-in-antt-text` | `CloserOfNothingInAnttText` | In a stretch of antt text inside a plug-in's syntax, a closer stands with no bracket open. | `closer: Token`; `until: EndingToken` |
| `comma-after-a-cofibration` | `CommaAfterACofibration` | `[ x, ]` stands where `[ x ]` is a cofibration. The error's place is the comma. | none |
| `constructor-declares-level-parameters` | `ConstructorDeclaresLevelParameters` | A brace group stands after a constructor's name. | none |
| `dashes-right-after-a-character` | `DashesRightAfterACharacter` | `--` stands right after a character after which it begins no comment. `not_drawn`: which character that is, if it is one that is not drawn. | `before: Quoted`; `not_drawn: Option<Box<NotYet>>` |
| `dashes-want-a-space` | `DashesWantASpace` | `--` stands right after a dot, where a segment or a field's name is read. | none |
| `declaration-begins-with-do` | `DeclarationBeginsWithDo` | The word `do` stands where a declaration begins. | none |
| `do-block-with-no-statement` | `DoBlockWithNoStatement` | A `do` has no statement after it. The error's place is the `do`. | none |
| `dot-after-a-name-has-no-use` | `DotAfterANameHasNoUse` | A dot right after a name has after it neither a segment, nor a space, nor the end of the line. | none |
| `dot-by-itself-has-no-use` | `DotByItselfHasNoUse` | A dot that follows no name has after it neither a name, nor a number, nor a space. | none |
| `empty-brackets-are-a-name` | `EmptyBracketsAreAName` | The name `[]` stands where a group in square brackets is wanted. | `group: BarGroup` |
| `empty-escape` | `EmptyEscape` | Nothing stands between `«` and `»`. | none |
| `equals-wanted-in-a-cofibration` | `EqualsWantedInACofibration` | A term stands in a cofibration with no `=` after it. | none |
| `escape-closer-with-no-opener` | `EscapeCloserWithNoOpener` | A `»` stands with no `«` before it. | none |
| `escape-not-closed` | `EscapeNotClosed` | A `«` has no `»` after it on its line. | none |
| `escape-set-tight-after-a-part` | `EscapeSetTightAfterAPart` | An escape begins in the middle of a part of a name. The error's place is the `«`. | none |
| `expected-and-found` | `ExpectedAndFound` | One thing is wanted by the grammar, and another stands there. The error's place is what stands there. `as_a_name`: A name is wanted, and what stands there is a reserved word that can be written as a name: the sentence says how. | `expected: Wanted`; `found: Token`; `as_a_name: Option<Rw>` |
| `field-declares-level-parameters` | `FieldDeclaresLevelParameters` | A brace group stands after a field's name. | none |
| `file-too-large` | `FileTooLarge` | The file is too large for antt's places, which count bytes in 31 bits. | none |
| `forbidden-character` | `ForbiddenCharacter` | A character that no text of antt's may hold. | `why: Box<NotYet>` |
| `group-closed-by-another-closer` | `GroupClosedByAnotherCloser` | A closer stands where the innermost open group wants another. The error's place is that closer. | `closer: Token`; `found: Token` |
| `group-never-closed` | `GroupNeverClosed` | A bracket group is open where its block, or the file, ends. The error's place is that end. | `opener: Token`; `opened_at: crate::message::Place`; `reached: Token` |
| `group-not-closed` | `GroupNotClosed` | A bracket group's contents end, and what comes next is not its closer. The error's place is what comes next. | `closer: Token`; `opener: Token`; `opened_at: crate::message::Place`; `found: Token` |
| `group-outside-the-header` | `GroupOutsideTheHeader` | A dot with a brace right after it stands below the file's header, outside the list of an `open`. | none |
| `header-line-below-a-declaration` | `HeaderLineBelowADeclaration` | A `use`, `from` or `mod` line stands below a declaration. | `line: Rw` |
| `hole-given-to-a-module` | `HoleGivenToAModule` | A hole stands among the terms that a `use` line gives to a module. | none |
| `hole-in-the-value-of-an-open` | `HoleInTheValueOfAnOpen` | A hole stands in the value that an `open` opens. The error's place is the hole. | none |
| `hole-of-no-operator` | `HoleOfNoOperator` | A word holds the mark of an argument place, and places and parts do not alternate in it. | `word: Quoted` |
| `implicit-binder-inside-an-expression` | `ImplicitBinderInsideAnExpression` | A brace group with a `:` stands inside an expression. | none |
| `instance-before-no-signature` | `InstanceBeforeNoSignature` | What `instance` and the marks after it stand before is no signature. The error's place is the first of those marks. | none |
| `instance-binder-inside-an-expression` | `InstanceBinderInsideAnExpression` | Instance brackets with a `:` stand inside an expression. | none |
| `last-statement-of-a-do-block-binds` | `LastStatementOfADoBlockBinds` | The last statement of a `do` block is a `let` or a bind. The error's place is that statement. | `then: AfterTheLastStatement` |
| `line-read-as-a-continuation` | `LineReadAsAContinuation` | On a line indented past the block's column stands what cannot go on with the item above. The error's place is the line's first token. `found`: what cannot go on with it. | `found: Token`; `in_a_do_block: bool` |
| `list-of-an-open-is-empty` | `ListOfAnOpenIsEmpty` | A pair of braces in the list of an `open` is empty. | none |
| `mark-of-a-body-on-an-axiom` | `MarkOfABodyOnAnAxiom` | `axiom` stands beside a mark that speaks of a definition's body. `mark`: the mark that speaks of a body. | `mark: Rw` |
| `mark-written-twice` | `MarkWrittenTwice` | One mark stands twice before a declaration. The error's place is the second. | `mark: Rw` |
| `marks-before-what-takes-none` | `MarksBeforeWhatTakesNone` | Marks stand before something that does not take them. `last`: the last of the marks. | `last: Rw`; `before: MarksBefore`; `found: Token` |
| `marks-out-of-order` | `MarksOutOfOrder` | The marks before a signature's name stand in another order than `unfoldable abbrev pub`, or `axiom pub`. | none |
| `mod-with-an-equals-sign` | `ModWithAnEqualsSign` | A `=` follows `mod` and a name. The error's place is the `=`. | none |
| `module-applied-in-another-form` | `ModuleAppliedInAnotherForm` | Levels or terms stand on a `use` line in no form that applies a module. The error's place is the first token that does not fit. | none |
