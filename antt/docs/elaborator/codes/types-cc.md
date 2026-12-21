































# The types of fields that `crates/antt-elab/src/elab/forms/cc.rs` declares
## `BoundOnComputing`
## `LawOfConstructors`
## `MetSoOften`
## `Needed`
## `NotConcluded`
## `ShownSides`
## `SidesApart`
## `Taken`
## `TriedAgain`
## `TwoLiterals`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A bound on what `cc` computes, and how often a call met it.
A call of `cc` that has left the goal's two sides apart: what it went by, and what it left out.
An equation that a call of `cc` took.
How to read them: `README.md`.
The two sides of an equation, said as `left ≡ right`.
Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.
Two literals of one type.
What `cc` computes only within a bound.
What `cc` concludes where two applications of constructors have been joined.
What a call of `cc` needs determined.
Whether `cc` tried again without one or another of the equations of a proof that the kernel refused.
| `a-later-type` | `ALaterType` | the reading of the normal form of a type, after two such readings were thrown away | none |
| `an-entry-with-no-instance` | `AnEntryWithNoInstance` | an entry that leaves something open, of which no term of the goal or of the other equations shows an instance | none |
| `an-entry` | `AnEntry` | an entry of the list | none |
| `apart` | `Apart` | two constructors are apart: from an equation between them the goal follows | none |
| `bound` | `BoundOnComputing` |  |
| `bounds_met` | `Vec<MetSoOften>` | the bounds of `BoundOnComputing` that were met |
| `by-a-law` | `ByALaw` | given by a law of constructors `from`: the two applications of constructors that the equations have joined. | `sides: ShownSides`; `law: LawOfConstructors`; `from: ShownSides` |
| `constructors-put-in` | `ConstructorsPutIn` | putting the constructors that the equations give into the terms | none |
| `entry` | `Entry` | an entry of the call's list `entry`: as it is written, cut after 120 bytes. | `entry: Quoted` |
| `equal-fields` | `EqualFields` | the fields of two equal record values, or pairs, are equal | none |
| `field-depends-on-an-earlier-one` | `FieldDependsOnAnEarlierOne` | the type of a field depends on an earlier field `field`: the field's two values. | `from: ShownSides`; `field: ShownSides` |
| `field` | `Field` | a field that is a path, of a hypothesis that is a record, or of such a field | `field: ShownTerm` |
| `fields` | `NotLookedInto` | what the look through the fields of the hypotheses that are records could not look into |
| `forms-in-between` | `FormsInBetween` | all the forms of terms that come of opening their definitions one at a time | none |
| `hypothesis` | `Hypothesis` | a hypothesis that is a path `name`: The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name. | `name: Option<NamedItem>` |
| `injective` | `Injective` | a constructor is injective: the fields of two applications of it are equal | none |
| `instance-not-copied` | `InstanceNotCopied` | an instance of an entry that leaves arguments open and cannot be copied `entry`: as it is written, cut after 120 bytes. `sides`: the instance's two sides. | `entry: Quoted`; `sides: ShownSides` |
| `instance` | `Instance` | an instance of an entry that leaves arguments open: a copy of the entry, with those written in | `instance: ShownTerm` |
| `instances_at_most` | `usize` | how many instances of one entry are taken at most |
| `kernels-look` | `KernelsLook` | the kernel's look at the terms into which constructors were put | none |
| `left` | `ShownTerm` |  |
| `left` | `ShownTerm` | the goal's left side |
| `literals` | `Option<TwoLiterals>` | if the laws of constructors were broken off: the first two different native literals that the equations had joined |
| `more_instances_fitted` | `Vec<Quoted>` | the entries of which more instances fitted than were taken, as they are written, each cut after 120 bytes |
| `most` | `u64` | the bound: so many steps |
| `normal-forms` | `NormalForms` | all the normal forms of terms | none |
| `not-since-an-entry-waits` | `NotSinceAnEntryWaits` | not at all: an entry leaves an argument open | none |
| `not-since-the-steps-were-spent` | `NotSinceTheStepsWereSpent` | not at all: the first proof spent the steps for that | none |
| `not_concluded_in_all` | `usize` | at how many constructors or data types something was not concluded |
| `not_concluded` | `Vec<NotConcluded>` | what was not concluded by the laws of constructors, and why: of the first 6, all but the fields whose values are too long to show whole |
| `nothing-to-leave-out` | `NothingToLeaveOut` | the proof took no equation | none |
| `numbers` | `bool` | they are numbers: their outermost constructor has one field |
| `one-form` | `OneForm` | the reading of one form of a term or of a type | none |
| `path-constructor` | `PathConstructor` | the declaration of their data type has a path constructor | `from: ShownSides`; `data_type: ShownTerm` |
| `proof-is-not-well-typed` | `ProofIsNotWellTyped` | the kernel refused the proof that the two are equal | `from: ShownSides` |
| `proof-takes-an-open-entry` | `ProofTakesAnOpenEntry` | the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied | `from: ShownSides` |
| `right` | `ShownTerm` |  |
| `right` | `ShownTerm` | the goal's right side |
| `sides` | `ShownSides` |  |
| `sides` | `Sides` | the normal forms of the sides of the goal and of the equations | none |
| `steps-of-laws` | `StepsOfLaws` | the steps that the laws of constructors take | none |
| `taken_in_all` | `usize` | how many equations were taken; one that a law gave past those named may have no proof |
| `taken` | `Vec<Taken>` | the first equations that were taken, 24 at most; not one that a law gave whose sides are too long to show whole |
| `the-goal` | `TheGoal` | the goal | none |
| `times` | `usize` | how many times the call met it |
| `unnamed` | `Unnamed` | a hypothesis that is a path and has no name, as a refusal shows it | `sides: ShownSides` |
| `without-each` | `WithoutEach` | without each in turn | none |
| `without-some` | `WithoutSome` | without some, until the steps for that were spent | none |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
