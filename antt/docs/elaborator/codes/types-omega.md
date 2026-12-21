# The types of fields that `crates/antt-elab/src/elab/forms/omega.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `AtAtoms`

What came of the listed lemmas that are taken at an atom.

| Field | Type | What it is |
|---|---|---|
| `facts` | `usize` | how many facts they brought |
| `wanted` | `Vec<ShownTerm>` | the first few premises that were not proved, so that a lemma which fits an atom was not taken there |
| `more_wanted` | `usize` | how many more there are |
| `cut_at` | `Option<TakenAndTried>` | one of these bounds was met, or the steps for the hypotheses that are functions or for the deep parts of lemmas were spent |
| `stopped_at` | `Option<BoundOfTheLastAttempt>` | The attempt with those facts stopped at this bound: what is told is the attempt before it. |

## `AtomAt`

An atom, a term that `omega` does not look into, with its value in a model.

| Field | Type | What it is |
|---|---|---|
| `atom` | `ShownTerm` |  |
| `value` | `i128` |  |

## `Bound`

A bound that the reading met.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `atoms` | `Atoms` | more atoms than `most` | `most: usize` |
| `cases` | `Cases` | more cases that had to be split than `most` | `most: usize` |
| `facts` | `Facts` | more facts about numbers than `most` | `most: usize` |
| `share` | `Share` | more steps than `most`, which is what `search` gives the attempt that it makes; `search` goes on, and does not show this refusal | `most: u64` |
| `splits` | `Splits` | more case splits in the goal than `most` | `most: usize` |

## `BoundOfTheLastAttempt`

A bound that the attempt which takes sums apart met: more of these than `most`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `atoms` | `Atoms` | atoms | `most: usize` |
| `facts` | `Facts` | facts about numbers | `most: usize` |
| `splits-made` | `SplitsMade` | case splits to make | `most: usize` |
| `splits-read` | `SplitsRead` | case splits that the goal brings | `most: usize` |
| `steps` | `Steps` | steps for one question to the solver | `most: usize` |

## `KindOfType`

What kind of type a type is, by its head form.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cubical-subtype` | `CubicalSubtype` | a cubical subtype | none |
| `data-type` | `DataType` | a declared data type | `name: NamedItem` |
| `extension` | `Extension` | an extension type of several dimensions | none |
| `function` | `Function` | a function of a term | none |
| `function-of-a-dimension` | `FunctionOfADimension` | a function of a dimension, of a cofibration or of a face's proof | none |
| `path` | `Path` | a path, and not between native numbers; `ends_in`: the type of its ends, if they have one and it is not the native numbers | `ends_in: Option<ShownTerm>` |
| `product` | `Product` | a structural product of so many types | `of: usize` |
| `record` | `Record` | a declared record | `name: NamedItem` |
| `record-type` | `RecordType` | a structural record type with so many fields | `fields: usize` |
| `universe` | `Universe` | a universe | none |

## `NotRead`

What a goal, or a part of one, that `omega` does not read is.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `has-a-private-field` | `HasAPrivateField` | A record one of whose fields is private to another module: no proof of it can be written where the call stands. `kind`: what kind of type it is, where that is known. | `kind: Option<KindOfType>`; `field: NamedItem` |
