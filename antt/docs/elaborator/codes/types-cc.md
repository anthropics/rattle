# The types of fields that `crates/antt-elab/src/elab/forms/cc.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `BoundOnComputing`

What `cc` computes only within a bound.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-later-type` | `ALaterType` | the reading of the normal form of a type, after two such readings were thrown away | none |
| `constructors-put-in` | `ConstructorsPutIn` | putting the constructors that the equations give into the terms | none |
| `forms-in-between` | `FormsInBetween` | all the forms of terms that come of opening their definitions one at a time | none |
| `kernels-look` | `KernelsLook` | the kernel's look at the terms into which constructors were put | none |
| `normal-forms` | `NormalForms` | all the normal forms of terms | none |
| `one-form` | `OneForm` | the reading of one form of a term or of a type | none |
| `sides` | `Sides` | the normal forms of the sides of the goal and of the equations | none |
| `steps-of-laws` | `StepsOfLaws` | the steps that the laws of constructors take | none |

## `LawOfConstructors`

What `cc` concludes where two applications of constructors have been joined.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `apart` | `Apart` | two constructors are apart: from an equation between them the goal follows | none |
| `equal-fields` | `EqualFields` | the fields of two equal record values, or pairs, are equal | none |
| `injective` | `Injective` | a constructor is injective: the fields of two applications of it are equal | none |

## `MetSoOften`

A bound on what `cc` computes, and how often a call met it.

| Field | Type | What it is |
|---|---|---|
| `bound` | `BoundOnComputing` |  |
| `most` | `u64` | the bound: so many steps |
| `times` | `usize` | how many times the call met it |

## `Needed`

What a call of `cc` needs determined.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `an-entry` | `AnEntry` | an entry of the list | none |
| `an-entry-with-no-instance` | `AnEntryWithNoInstance` | an entry that leaves something open, of which no term of the goal or of the other equations shows an instance | none |
| `the-goal` | `TheGoal` | the goal | none |

## `NotConcluded`

Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `field-depends-on-an-earlier-one` | `FieldDependsOnAnEarlierOne` | the type of a field depends on an earlier field `field`: the field's two values. | `from: ShownSides`; `field: ShownSides` |
| `path-constructor` | `PathConstructor` | the declaration of their data type has a path constructor | `from: ShownSides`; `data_type: ShownTerm` |
| `proof-is-not-well-typed` | `ProofIsNotWellTyped` | the kernel refused the proof that the two are equal | `from: ShownSides` |
| `proof-takes-an-open-entry` | `ProofTakesAnOpenEntry` | the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied | `from: ShownSides` |

