
















# The types of fields that `crates/antt-elab/src/elab/forms/grind/told.rs` declares
## `Count`
## `FailsAt`
## `NotTaken`
## `Outside`
## `TermAt`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A count of `grind`'s.
A form that is outside what `grind` builds proofs of.
A term and the value that it is taken to have; or the two sides of an equation.
How to read them: `README.md`.
Values at which the goal fails.
What had no instance in the first search.
| `arguments` | `Arguments` | the arguments of a function that is read as a lemma | none |
| `arithmetic` | `Arithmetic` | the work of the solver for numbers | none |
| `cases` | `Cases` | the cases of `-`, `min`, `max`, `%` and `≢` inside the arithmetic | none |
| `check` | `Check` | the steps for computing the goal and the hypotheses at trial values | none |
| `comparisons` | `Comparisons` | comparisons of terms that differ only in code that is not looked into, and attempts to prove premises as goals of their own | none |
| `data-type` | `DataType` | a data type with indices or path constructors | none |
| `depth` | `Depth` | how deep a statement is taken apart | none |
| `goal-over-the-interval` | `GoalOverTheInterval` | a function of a dimension, of a cofibration or of a face's proof | none |
| `hypotheses` | `Vec<Quoted>` | the first few hypotheses, or fields of such, that it read as lemmas |
| `instances` | `Instances` | instances of lemmas | none |
| `matches` | `Matches` | the times that a lemma's key is held against a term | none |
| `more` | `usize` | how many more terms have a value |
| `nesting` | `Nesting` | how deep a computation nests | none |
| `pairs` | `Pairs` | the pairs of parts that are gone through in two values that are to be equal | none |
| `part` | `Option<ShownTerm>` | the part of the goal that was to be proved; none where it is too long to show |
| `parts` | `Parts` | the parts of one statement | none |
| `reach` | `Reach` | how far from the text, or from the goal, a lemma is taken | none |
| `records` | `Records` | records and pairs opened | none |
| `shut` | `Option<Shut>` | that part, if the call cannot build it from its fields, and the values are not checked |
| `size` | `Size` | the size of a term that is written into the proof | none |
| `splits` | `Splits` | case splits | none |
| `steps` | `Steps` | the steps that the call may take | `most: u64` |
| `tactic` | `NamedItem` | which found them |
| `term` | `ShownTerm` |  |
| `terms` | `Terms` | terms in sight | none |
| `type-changes-twice` | `TypeChangesTwice` | a chain of equations that changes type more than once | none |
| `type-not-told` | `TypeNotTold` | a term whose type or parts it cannot work out | none |
| `types` | `Types` | the types that are read to see whether they are statements | none |
| `under-a-binder` | `UnderABinder` | an equation under a function or record type that binds a variable | none |
| `unrolled` | `Unrolled` | the terms split on in one case, past which no term of a recursive type is split on | none |
| `value-to-be-found` | `ValueToBeFound` | a field of the goal that is a value, where no value that was tried proves the later fields | none |
| `value` | `ShownTerm` |  |
| `values` | `Vec<TermAt>` |  |
| `ways` | `Ways` | the ways in which one lemma's key fits the terms in sight | none |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
