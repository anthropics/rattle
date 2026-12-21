# The types of fields that `crates/antt-elab/src/matter/nested_recursion.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Around`

What stands around the type being declared, which decides what the advice says.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `data` | `Data` | a data type | `named: NamedItem`; `constructors: Vec<NamedItem>` |
