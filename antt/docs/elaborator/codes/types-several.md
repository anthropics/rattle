# The types of fields that `crates/antt-elab/src/elab/forms/several.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `GoesBy`

Something that a tactic's call goes by.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `goal` | `Goal` | the call's goal | none |
| `hypothesis` | `Hypothesis` | a variable in reach `name`: The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name. | `name: Option<NamedItem>` |
| `listed-term` | `ListedTerm` | a term of the call's list `entry`: as it is written, cut after 60 bytes. | `entry: Quoted` |

## `Rewritten`

What a call rewrites.

| Form | Variant | What it says | Fields |
