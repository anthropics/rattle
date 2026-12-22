




# The types of fields that `crates/antt-elab/src/matter/unreachable_clause.rs` declares
## `RuledOut`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
How to read them: `README.md`.
Why a clause can never apply.
| `decided` | `Decided` | where its pattern has a constructor, the index equations have decided this value, which is another | `value: Box<Valued>` |
| `refuted` | `Refuted` | the index equations of its case refute it; `by`: the equation that the last step refuted, where that is known | `by: Option<Box<Equation>>` |
| Form | Variant | What it says | Fields |
|---|---|---|---|
