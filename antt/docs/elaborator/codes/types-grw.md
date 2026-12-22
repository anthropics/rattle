
















# The types of fields that `crates/antt-elab/src/elab/forms/grw.rs` declares
## `Needs`
## `NoKind`
## `NoRule`
## `Unfinished`
## `WhereItFell`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A congruence that fitted a place, and could not be used there.
How to read them: `README.md`.
What `grw` needs determined, and for what.
What an entry that is no rule is, by the shape of its type.
Where the use of a congruence fell.
Why an entry's type has the shape of no kind of entry.
| `a-premise-is-left` | `APremiseIsLeft` | a part was rewritten, and this premise, which relates no part, was left | `premise: ShownTerm` |
| `a-side-of-the-goal` | `ASideOfTheGoal` | a side of the goal, to walk it | none |
| `argument-not-shown` | `ArgumentNotShown` | the place does not show this argument of the congruence | `argument: NamedItem` |
| `argument-of-another-type` | `ArgumentOfAnotherType` | what the place gives for this argument is not of the argument's type | `argument: NamedItem` |
| `back` | `bool` | its right side is the one that was tried, and it fitted: only the side that the wanted proof starts from is tried |
| `carries-a-proof-under-its-own-argument` | `CarriesAProofUnderItsOwnArgument` | it carries a proof under an argument of its own | none |
| `congruence` | `Congruence` | it carries a relation from arguments to a whole | none |
| `congruence` | `Quoted` |  |
| `elsewhere` | `Elsewhere` | not known | none |
| `ends-in-no-relation` | `EndsInNoRelation` | it ends in no relation applied to two sides | none |
| `fell_at` | `WhereItFell` |  |
| `fits-everything` | `FitsEverything` | both its sides are bare variables, and it is no transitivity | none |
| `place` | `ShownTerm` |  |
| `reflexivity` | `Reflexivity` | it ends in `R a a` | none |
| `the-goals-two-sides` | `TheGoalsTwoSides` | the goal, to read its two sides by a listed transitivity | none |
| `transitivity` | `Transitivity` | it ends in `R a c`, from `R a b` and `R b c` | none |
| `what-is-left` | `WhatIsLeft` | what is left of the goal after the last rule, to close it by a reflexivity | none |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
