# The types of fields that `crates/antt-elab/src/matter/constructor_of_wrong_type.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `EndsIn`

Binders of the expected type were peeled for the constructor's missing fields.

| Field | Type | What it is |
|---|---|---|
| `data_type` | `Option<NamedItem>` | the data type that the expected type ends in, where its declaration can be read |
| `refl_at_a_path` | `bool` | the expected type is a path's, and the constructor is `Prim.refl` |

## `Owners`
