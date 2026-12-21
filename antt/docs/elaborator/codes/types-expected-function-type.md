










# The types of fields that `crates/antt-elab/src/matter/expected_function_type.rs` declares
## `AtBinder`
## `LeftOver`
## `NoArgumentToMatchOn`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A binder of a λ.
How to read them: `README.md`.
The explicit arguments that a call writes beyond what its head takes.
What a function type has where an `elim [ … ]` wants an argument to match on.
| `arguments` | `usize` | how many, the one that is refused among them |
| `at-no-data-type` | `AtNoDataType` | an argument whose type is no data type | `ty: ShownTerm`; `head: HeadKind` |
| `head` | `NamedItem` |  |
| `name` | `Name` | a name, or `_` | `written: NamedItem` |
| `none` | `None` | no explicit argument: what is left of the type after its implicit arguments, and that type's head form | `rest: ShownTerm`; `head: HeadKind` |
| `of-a-binder-sort` | `OfABinderSort` | an argument of one of the three sorts that only a binder ranges over | `sort: BinderSort` |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `tuple-pattern` | `TuplePattern` | a tuple pattern | none |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|---|
|---|---|---|---|
