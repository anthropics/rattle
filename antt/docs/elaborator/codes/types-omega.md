





































# The types of fields that `crates/antt-elab/src/elab/forms/omega.rs` declares
## `AtAtoms`
## `AtomAt`
## `Bound`
## `BoundOfTheLastAttempt`
## `KindOfType`
## `NotRead`
## `PartOfTheGoal`
## `Reading`
## `StandsIn`
## `TakenAndTried`
## `Untied`
## `WayStep`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A bound that the attempt which takes sums apart met: more of these than `most`.
A bound that the reading met.
A part of the goal: a field of a record or of a pair, or what a function ends in.
A step of the way to a part of the goal.
A variable that stands for a proof of an earlier part of the goal, where a later part that mentions that proof is looked at.
An atom, a term that `omega` does not look into, with its value in a model.
An atom, and a variable that it names.
How often the lemmas at an atom may be taken for one statement, how often they may lead on to a larger atom, and how many statements of their premises may be tried.
How to read them: `README.md`.
What `omega` read before it found no proof.
What a goal, or a part of one, that `omega` does not read is.
What came of the listed lemmas that are taken at an atom.
What kind of type a type is, by its head form.
| `a_product_was_left_past` | `Option<usize>` | A product came to more than so many monomials, and was not multiplied out. |
| `apart` | `usize` | hypotheses that were read and share no atom with the goal, directly or through others |
| `at_atoms` | `Option<AtAtoms>` | what came of the listed lemmas that are taken at an atom, if one fitted an atom |
| `atom` | `ShownTerm` |  |
| `atom` | `ShownTerm` |  |
| `atoms` | `Atoms` | atoms | `most: usize` |
| `atoms` | `Atoms` | more atoms than `most` | `most: usize` |
| `beyond` | `usize` | hypotheses that were left out because a bound was met in them |
| `cases` | `Cases` | more cases that had to be split than `most` | `most: usize` |
| `cubical-subtype` | `CubicalSubtype` | a cubical subtype | none |
| `cut_at` | `Option<TakenAndTried>` | one of these bounds was met, or the steps for the hypotheses that are functions or for the deep parts of lemmas were spent |
| `data-type` | `DataType` | a declared data type | `name: NamedItem` |
| `extension` | `Extension` | an extension type of several dimensions | none |
| `facts` | `Facts` | facts about numbers | `most: usize` |
| `facts` | `Facts` | more facts about numbers than `most` | `most: usize` |
| `facts` | `usize` | how many facts they brought |
| `field` | `Field` | into a field | `name: NamedItem` |
| `fields` | `Option<NotLookedInto>` | what the walk over the fields of records could not look into, if there was a field or a seal at all |
| `from_fields` | `Option<usize>` | how many of those come from the fields of hypotheses that are records, if there was a field or a seal at all |
| `function-of-a-dimension` | `FunctionOfADimension` | a function of a dimension, of a cofibration or of a face's proof | none |
| `function` | `Function` | a function of a term | none |
| `grown` | `usize` |  |
| `has-a-private-field` | `HasAPrivateField` | A record one of whose fields is private to another module: no proof of it can be written where the call stands. `kind`: what kind of type it is, where that is known. | `kind: Option<KindOfType>`; `field: NamedItem` |
| `hypotheses_read` | `usize` | hypotheses in reach, binders of the goal's own and entries of the list that were read |
| `more_wanted` | `usize` | how many more there are |
| `multiplying_stopped_at` | `Option<usize>` | The attempt with the products multiplied out stopped at its bound of so many atoms: what is told is an attempt without that. |
| `of-a-kind` | `OfAKind` | a type of this kind | `kind: KindOfType` |
| `part` | `Option<PartOfTheGoal>` | the part of the goal that was to be proved, if it is not the whole |
| `path` | `Path` | a path, and not between native numbers; `ends_in`: the type of its ends, if they have one and it is not the native numbers | `ends_in: Option<ShownTerm>` |
| `product` | `Product` | a structural product of so many types | `of: usize` |
| `record-type` | `RecordType` | a structural record type with so many fields | `fields: usize` |
| `record` | `Record` | a declared record | `name: NamedItem` |
| `share` | `Share` | more steps than `most`, which is what `search` gives the attempt that it makes; `search` goes on, and does not show this refusal | `most: u64` |
| `shown` | `ShownTerm` |  |
| `splits-made` | `SplitsMade` | case splits to make | `most: usize` |
| `splits-read` | `SplitsRead` | case splits that the goal brings | `most: usize` |
| `splits` | `Splits` | more case splits in the goal than `most` | `most: usize` |
| `splits` | `usize` | How many case splits it made; what is told is one case of them. (Which case of each is not kept: a case's number says nothing without its split, which is no datum yet.) |
| `splitting_stopped_at` | `Option<BoundOfTheLastAttempt>` | The attempt that takes sums apart stopped at this bound: what is told is the attempt before it. |
| `statement` | `usize` | its number among the statements that the goal comes to, from 1 |
| `statements` | `usize` | how many those are |
| `steps` | `Steps` | steps for one question to the solver | `most: usize` |
| `stopped_at` | `Option<BoundOfTheLastAttempt>` | The attempt with those facts stopped at this bound: what is told is the attempt before it. |
| `stuck-on-a-native-operation` | `StuckOnANativeOperation` | stuck on a native operation, which computes at literals alone | `operation: NamedItem` |
| `stuck-on-a-variable` | `StuckOnAVariable` | Stuck on a variable. `splitting_helps`: it is the variable itself that is eliminated, and a text can write it: so it computes once the variable is split into its cases. | `variable: NamedItem`; `splitting_helps: bool` |
| `stuck-on-what-does-not-unfold` | `StuckOnWhatDoesNotUnfold` | Stuck on a definition that does not unfold where the call stands. `in_a_signature`: the call stands in a signature, which is read with nothing unfolded. | `definition: NamedItem`; `in_a_signature: bool` |
| `taken` | `usize` |  |
| `tried` | `usize` |  |
| `turned` | `Option<ShownTerm>` | what a listed rule has turned the goal, or that part, into |
| `under_a_binder` | `bool` | it lies under a binder of the goal's own |
| `under` | `Under` | under a binder of the goal's own | `binder: NamedItem` |
| `universe` | `Universe` | a universe | none |
| `unread` | `usize` | hypotheses in reach that are no numbers and that it does not read |
| `untried` | `usize` | groups of those of which it did not find out whether they are absurd by themselves |
| `value` | `i128` |  |
| `variable` | `NamedItem` |  |
| `variable` | `ShownTerm` |  |
| `wanted` | `Vec<ShownTerm>` | the first few premises that were not proved, so that a lemma which fits an atom was not taken there |
| `way` | `Vec<WayStep>` | the way to the part whose proof it stands for |
| `way` | `Vec<WayStep>` | what one writes after a proof of the goal to come to it |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
