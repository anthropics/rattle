# The types of fields that `crates/antt-elab/src/elab/forms/grw.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Needs`

What `grw` needs determined, and for what.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-side-of-the-goal` | `ASideOfTheGoal` | a side of the goal, to walk it | none |
| `the-goals-two-sides` | `TheGoalsTwoSides` | the goal, to read its two sides by a listed transitivity | none |
| `what-is-left` | `WhatIsLeft` | what is left of the goal after the last rule, to close it by a reflexivity | none |

## `NoKind`

Why an entry's type has the shape of no kind of entry.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `carries-a-proof-under-its-own-argument` | `CarriesAProofUnderItsOwnArgument` | it carries a proof under an argument of its own | none |
| `ends-in-no-relation` | `EndsInNoRelation` | it ends in no relation applied to two sides | none |
| `fits-everything` | `FitsEverything` | both its sides are bare variables, and it is no transitivity | none |

## `NoRule`

What an entry that is no rule is, by the shape of its type.
