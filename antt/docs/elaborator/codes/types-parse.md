# The types of fields that `crates/antt-elab/src/matter/parse.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AfterTheLastStatement`

What comes after the last statement of a `do` block.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-line-that-went-on` | `ALineThatWentOn` | something else, and a line behind a `do` block inside the statement was read as part of the statement | none |
| `an-in-on-the-next-line` | `AnInOnTheNextLine` | an `in` at the statements' column, which has ended the block, and the statement is a `let` | none |
| `something-else` | `SomethingElse` | something of which the sentence says nothing | none |
| `the-semicolon-of-a-record` | `TheSemicolonOfARecord` | on the same line, a `;`, which is a record's and has ended the block | none |

## `BarGroup`

A group in square brackets whose parts are set apart by bars.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-system` | `ASystem` | the faces of a system | none |
| `the-cases` | `TheCases` | the cases of an `elim` | none |
| `the-tubes` | `TheTubes` | the tubes of a composition | none |

## `DelimitersCounted`

How the delimiters of an imported syntax were counted to find where a use ends.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `outside-comments-and-quoted-texts` | `OutsideCommentsAndQuotedTexts` | each but those in a comment of antt's and in a quoted text of antt's | none |
| `wherever-they-stand` | `WhereverTheyStand` | each wherever it stands, in a string or a comment of either language too | none |

## `FaultOfAnExtent`

What is wrong with a plug-in's answer on where a use of its syntax ends.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `answered-no-place` | `AnsweredNoPlace` | the byte that it gave is no place in the text behind the opener | `byte: usize` |
| `answered-where-no-closer-stands` | `AnsweredWhereNoCloserStands` | at the byte that it gave the closer does not stand | `byte: usize` |
| `asked-to-read-from-no-place` | `AskedToReadFromNoPlace` | before it answered, it asked antt to read antt text from a byte that is no place in the body | `byte: usize` |
| `refused-at-no-place` | `RefusedAtNoPlace` | it refused the use at a place that is none in the text at or behind the opener `start`: the bytes at which it refused: the first, and the one behind the last. `saying`: what it said. | `start: u32`; `end: u32`; `saying: Box<NotYet>` |

## `MadeFor`

What antt made a segment of a name for.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-body` | `ABody` | `f.@unfolding` | none |
| `a-function-of-a-where-block` | `AFunctionOfAWhereBlock` | `f.@where.g` | none |
| `an-abbrev-of-a-block` | `AnAbbrevOfABlock` | `f.@abbrev` | none |
| `an-unfold-in` | `AnUnfoldIn` | `x.@unfold-1` | none |
| `something-else` | `SomethingElse` | `f.@3`, or another of which the sentence says no more | none |

## `MarksBefore`

What marks stand before, that does not take them.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `an-unfolding-line` | `AnUnfoldingLine` | an `unfolding` line | none |
| `axiom-before-no-signature` | `AxiomBeforeNoSignature` | `axiom` is among them, and no signature follows | none |
| `mark-of-a-body-before-no-definition` | `MarkOfABodyBeforeNoDefinition` | a mark that speaks of a body stands before a declaration that has none | none |
| `no-declaration` | `NoDeclaration` | nothing that a declaration begins with | none |
| `pub-before-a-block` | `PubBeforeABlock` | `pub` is among them, and a `mutual` or a `mod _` block follows | none |

## `NotReadBack`

Why a body that a plug-in gave to the formatter would not be read back as one body.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `begins-a-token-with-the-brace` | `BeginsATokenWithTheBrace` | the syntax opens with `{`, and with the body's first character, `-` or `!`, that makes one token of antt's | `first: Quoted` |
| `ends-early` | `EndsEarly` | read again, it ends at a closer inside it `after`: so many of its bytes stand before that closer. `of`: so many bytes it has. | `after: usize`; `of: usize` |
| `holds-a-forbidden-character` | `HoldsAForbiddenCharacter` | it holds a character that no text of antt's may hold `code_point`: the character's number in Unicode. | `code_point: u32` |
| `refused` | `Refused` | read again, it is refused `saying`: what is said of it. | `saying: Box<NotYet>` |

## `Note`

A note that the parser puts after what it has found, in brackets: a likely cause, or antt's way of what the text may have meant. (An entry of the message's additions: `crate::matter::Added::NotedByTheParser`.)

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `if-meant-as-a-name` | `IfMeantAsAName` | how the reserved word at the error's place is written as a name | `word: Rw` |
| `part-is-no-name` | `PartIsNoName` | a name at or before the error has a part that is no name | `at: crate::message::Place`; `name: Quoted` |
| `read-as-one-name` | `ReadAsOneName` | a name near the error looks like a square bracket set tight against what it holds | `name: Quoted` |
| `read-as-one-name-in-short` | `ReadAsOneNameInShort` | the same, as the layout pass says it, which does not say that `` and `` are characters of names | `name: Quoted` |
| `semicolon-ended-a-do-block` | `SemicolonEndedADoBlock` | the `;` before the record's field that is refused has ended a `do` block | `at: crate::message::Place` |
| `slip-of-form` | `SlipOfForm` | what the text may have been meant for, by its form | `slip: Slip` |
| `stray-sign` | `StraySign` | a sign of antt's own stands where it cannot: what it may have been meant for | `sign: Quoted` |
| `written-so-elsewhere` | `WrittenSoElsewhere` | something at or before the error is written as in another language: antt's way of it | `written: Quoted` |

## `NumeralReadAs`

What a numeral is read as that must fit in 32 bits.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-precedence-level` | `APrecedenceLevel` | the precedence of a fixity line | none |
| `a-projection` | `AProjection` | the number of a positional field | none |
| `a-universe-level` | `AUniverseLevel` | a universe level, or what is added to one | none |

## `Slip`

A slip of form, that no single spelling shows. The lexer, the parser or the scope checker knows it where it refuses the text, and asks for its hint there by name (`crate::habits::of_a_slip`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `as-in-a-records-value` | `AsInARecordsValue` | `record { x as y = e }` | none |
| `as-pattern` | `AsPattern` | `n@(suc m)` in a pattern (the lexer says it of every `@` but a mark's, `x@1`: it cannot tell a pattern from a term) | none |
| `ascription` | `Ascription` | `(e : A)` right of a `=` | none |
| `bare-number` | `BareNumber` | `from M use 0`, `3 : A`, `λ 0. e`, `(0 : A) → B` | none |
| `binders-before-the-colon` | `BindersBeforeTheColon` | `f (x : A) : B`, `f (x : A) = e` | none |
| `braces-after-a-lambda` | `BracesAfterALambda` | `λ { p → a ; q → b }`, `λ where`; `λ {x y}. e`, `λ {x : A}. e` | none |
