# The types of fields that `crates/antt-elab/src/matter/at_a_limit.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Phase`

What an elaboration's steps are spent on (`elab::Phase`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `clauses` | `Clauses` | the clause compiler | none |
| `confirmation` | `Confirmation` | the check that the written clauses hold of what they were compiled to | none |
| `signature` | `Signature` | the signature | none |
| `terms` | `Terms` | terms, and whatever no other kind claims | none |
| `unification` | `Unification` | every run of the unifier, with the solving that it sets off | none |
| `zonking` | `Zonking` | putting solutions in the places of solved metavariables | none |

## `Question`

What a task was deciding when it stopped.

| Field | Type | What it is |
|---|---|---|
| `doing` | `NotYet` | the question, as it stands after "it stopped while" |
| `about` | `NotYet` | what is told about that question |

## `SpentOn`
