# The types of fields that `crates/antt-elab/src/matter/type_mismatch.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Bound`

The binders that were peeled off the expected type for a constructor's missing fields, by their names, the outermost first. Said as " (`x`, `y`)" after their number; not at all if none of them has a name.

It holds `Vec<NamedItem>`, and the report writes it as that.

## `FieldElsewhere`

Where the nearest records are that do have a field which one record lacks. Either list is empty where antt found none.

| Field | Type | What it is |
|---|---|---|
| `further_out` | `Vec<NamedItem>` | the last projections of the term, without which it is of such a record |
| `further_in` | `Vec<NamedItem>` | the projections that lead from the term to such a record |

## `FieldNamedBy`

What names a field of a record.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `open` | `Open` | the list of an `open` | none |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `projection` | `Projection` | a projection, `.f` or `.3` | none |

## `Fields`

How many fields a constructor has.

| Field | Type | What it is |
|---|---|---|
| `fields` | `usize` | all of them |
