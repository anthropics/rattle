# The types of fields that `crates/antt-elab/src/matter/expected_function_type.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AtBinder`

A binder of a λ.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `name` | `Name` | a name, or `_` | `written: NamedItem` |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `tuple-pattern` | `TuplePattern` | a tuple pattern | none |

## `LeftOver`
