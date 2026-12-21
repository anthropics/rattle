

























# The types of fields that `crates/antt-elab/src/matter/cannot_infer.rs` declares
## `CheckedOnly`
## `GivenOption`
## `LooksInto`
## `Mentioned`
## `SectionStatesNoType`
## `StatesNoType`
## `WaitedFor`
## `WaitedForALevel`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A form that has no rule of synthesis, or none as it is written.
An option as a call of a tactic gives it: `depth 7`.
How to read them: `README.md`.
The first thing that a term mentions and that is not determined yet.
The level metavariable that a match needs to know.
The metavariable or the hole that a match needs to know.
What of its text an `elim` expression that waits has to look into.
Why a constructor states no type of its own where it stands.
Why a section of a constructor states no type of its own.
| `a-hole` | `AHole` | a hole | `which: Open` |
| `a-level` | `ALevel` | A level. `a_part_of`: the metavariable that the level belongs to, if any: a type that was refined, or a hole. | `which: FirstOpen`; `a_part_of: Option<Open>`; `decided_by: NotYet` |
| `a-metavariable` | `AMetavariable` | any other metavariable | `which: Open`; `decided_by: NotYet` |
| `a-term-that-waits` | `ATermThatWaits` | a term whose check waits | `undetermined: Undetermined` |
| `decided_by` | `NotYet` | what decides it: what to write |
| `elim` | `Elim` | `elim` without its scrutinee or its motive | none |
| `empty-record` | `EmptyRecord` | `record {}` | none |
| `endpoint` | `Endpoint` | `0` or `1` | none |
| `hcom` | `Hcom` | `hcom` | none |
| `lambda` | `Lambda` | a λ | none |
| `not-exactly-applied` | `NotExactlyApplied` | it is not applied to exactly its fields and dimensions | none |
| `number` | `u64` |  |
| `numeral` | `Numeral` | a numeral | none |
| `path-constructor` | `PathConstructor` | it is a path constructor | none |
| `quoted-text` | `QuotedText` | a quoted text | none |
| `reason` | `Reason` | whose it is, and where it was introduced: the clause after the sentence |
| `reason` | `Reason` | whose it is, and where it was introduced: the clause after the sentence |
| `record-value` | `RecordValue` | `record { … }` with fields | none |
| `several-declare-it` | `SeveralDeclareIt` | several data types declare it | none |
| `several-declare-it` | `SeveralDeclareIt` | several data types in scope have a constructor of this name | none |
| `shown_as` | `MetaName` |  |
| `system` | `System` | a system | none |
| `the-expected-type` | `TheExpectedType` | the type that is expected of an `elim [ … ]` with no scrutinee: it is stuck on what is open | none |
| `the-type-of-an-argument` | `TheTypeOfAnArgument` | the type of an argument of the form's own function, the first that names what is open: of what is matched on, or of an implicit argument that the form opens before it | `ty: ShownTerm` |
| `the-type-of-what-is-matched` | `TheTypeOfWhatIsMatched` | the type of what is matched on, the scrutinee or a part of it: it is stuck on what is open | none |
| `tuple` | `Tuple` | a tuple | none |
| `undetermined` | `Undetermined` | it, with what decides it, and, if it stands in for a term that waits for its type, what that waits for |
| `unfold` | `Unfold` | `unfold … in` | none |
| `vin` | `Vin` | `vin` | none |
| `what-is-open` | `WhatIsOpen` | something else that is stuck on what is open, such as an index | none |
| `word` | `DeclaredSyntax` |  |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
