# The types of fields that `crates/antt-elab/src/matter/cannot_infer.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `CheckedOnly`

A form that has no rule of synthesis, or none as it is written.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `elim` | `Elim` | `elim` without its scrutinee or its motive | none |
| `empty-record` | `EmptyRecord` | `record {}` | none |
| `endpoint` | `Endpoint` | `0` or `1` | none |
| `hcom` | `Hcom` | `hcom` | none |
| `lambda` | `Lambda` | a λ | none |
| `numeral` | `Numeral` | a numeral | none |
| `quoted-text` | `QuotedText` | a quoted text | none |
| `record-value` | `RecordValue` | `record { … }` with fields | none |
| `system` | `System` | a system | none |
| `tuple` | `Tuple` | a tuple | none |
| `unfold` | `Unfold` | `unfold … in` | none |
| `vin` | `Vin` | `vin` | none |

## `GivenOption`

An option as a call of a tactic gives it: `depth 7`.

| Field | Type | What it is |
|---|---|---|
| `word` | `DeclaredSyntax` |  |
| `number` | `u64` |  |

## `LooksInto`

What of its text an `elim` expression that waits has to look into.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `the-expected-type` | `TheExpectedType` | the type that is expected of an `elim [ … ]` with no scrutinee: it is stuck on what is open | none |
| `the-type-of-an-argument` | `TheTypeOfAnArgument` | the type of an argument of the form's own function, the first that names what is open: of what is matched on, or of an implicit argument that the form opens before it | `ty: ShownTerm` |
| `the-type-of-what-is-matched` | `TheTypeOfWhatIsMatched` | the type of what is matched on, the scrutinee or a part of it: it is stuck on what is open | none |
| `what-is-open` | `WhatIsOpen` | something else that is stuck on what is open, such as an index | none |

## `Mentioned`
