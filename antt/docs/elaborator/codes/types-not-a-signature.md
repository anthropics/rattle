# The types of fields that `crates/antt-elab/src/matter/not_a_signature.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `ClosedByAConstructor`

How the way back to a `data` declaration closes, where it is not by the declaration's own name.

| Field | Type | What it is |
|---|---|---|
| `named_by` | `NamedItem` | the member of the block that names the constructor: the last on the way, or the function itself |
| `constructor` | `NamedItem` |  |

## `Item`

What an item is that antt does not take for a definition.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `constructor` | `Constructor` | a constructor | none |
| `data-type` | `DataType` | a data type | none |
| `not-loaded` | `NotLoaded` | a definition of a cached module that is not loaded yet. (The run that meets one counts for nothing, and is made again with the module loaded: no caller is known to see this.) | none |
| `projection` | `Projection` | the projection function of a record's field | none |
| `record` | `Record` | a declared record | none |
| `ruleset` | `Ruleset` | a `ruleset` | none |
| `tactic` | `Tactic` | a tactic | none |

