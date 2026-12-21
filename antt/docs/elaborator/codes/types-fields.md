# The types of fields that `crates/antt-elab/src/elab/forms/fields.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `CutAt`

The bound for which a walk over the fields of records left fields out.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `records` | `Records` | it enters so many records that have a field at most, and as many with labels and no name, and goes so deep at most `first_not_entered`: the first record that this bound kept the walk from entering. | `most: u32`; `deep: u32`; `first_not_entered: Option<ShownTerm>` |
| `steps` | `Steps` | to see which fields are records took more steps of computing than so many | `most: u64` |

## `NotLookedInto`

