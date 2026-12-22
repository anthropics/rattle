





































# The types of fields that `crates/antt-elab/src/elab/forms/rw.rs` declares
## `Endpoint`
## `IllTypedMotive`
## `LeftOpen`
## `LooksLikeAnInstance`
## `NoOccurrence`
## `NoPath`
## `NotSettled`
## `OfThePath`
## `ShutCall`
## `SoughtAsASideCondition`
## `Turned`
## `TurnedBy`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A definition whose calls a search has left as calls.
A motive that the kernel refuses.
A part of an equation's path `a ≡ b`.
A part of what is rewritten that looks like an instance of an equation's side, and is not known to be one.
A search for an endpoint of a path that found no occurrence, and what was found out besides.
An argument that an equation leaves open, and that nothing settles.
An argument that an equation of the list leaves open, by its place among those.
An endpoint of a path.
How the entry of the list is written that takes the equation the other way round.
How to read them: `README.md`.
What the type of an equation is that is no path type.
What turns an entry round.
Whether a proof of an argument was looked for among the hypotheses and the list, as `simp` looks for a side condition.
| `a-cube` | `ACube` | an extension type over another number of dimensions than one | `dimensions: usize` |
| `a-data-type` | `ADataType` | another data type | none |
| `a-function-type` | `AFunctionType` | a function type of terms alone that ends in no extension type and not in `Prim.Id` | none |
| `a_listed_term_could_fill_it` | `bool` | Whether a term of its type, added to the list, could fill it, so that the sentence offers that too. Not where the argument is itself a type, since every type of its universe would fit, nor where its type is not known. |
| `among` | `u32` | how many the equation leaves open |
| `argument` | `LeftOpen` |  |
| `argument` | `LeftOpen` |  |
| `by` | `TurnedBy` |  |
| `dropping-the-arrow` | `DroppingTheArrow` | its `←` is left out | none |
| `endpoint` | `Endpoint` | the endpoint that the call is to replace | none |
| `endpoint` | `ShownTerm` | The endpoint that was looked for. It and `whole` are printed by one assignment of names, and with every implicit argument written if that is what tells them apart. |
| `entry` | `Quoted` | the equation, as the list has it, without its `←` if it has one |
| `gave_up` | `bool` | the search for those of them that can be rewritten ran out of steps |
| `in-vain` | `InVain` | it was, and none was found `cut_short_by`: the bound that cut the search short, if one did. | `cut_short_by: Option<BoundMet>` |
| `item` | `NamedItem` | the definition; `to_write` is what to put in the list |
| `left_as_they_stand` | `u32` | how many positions the search did not go into, since it does not search a shape such as a `box` |
| `left_unsearched` | `Option<NotYet>` | what is said of the positions that the search left unsearched or untested, if there are any |
| `left` | `Left` | at `0` | none |
| `looked_inside_in_all` | `u32` | how many it looked inside in all |
| `looked_inside` | `Vec<NamedItem>` | the definitions that the search looked inside, first opened first: the first five at most |
| `named` | `Option<Box<NamedItem>>` | its binder's name, where known |
| `no` | `No` | it is no side condition | none |
| `not_tested` | `u32` | how many positions were searched inside and not tested themselves, since the search could not derive their type |
| `nth` | `u32` | which of them, from 1, implicit ones counted |
| `occurrences` | `usize` | how many occurrences the variable stands in place of |
| `of_type` | `Option<ShownTerm>` | The argument's type. A long one may be shown computed. `None`: it is not known, and the sentence has nothing between its backticks. |
| `refusal` | `KernelsRefusal` |  |
| `rewrites` | `Rewritten` |  |
| `rewrites` | `Rewritten` |  |
| `rewrites` | `Rewritten` |  |
| `rewrites` | `Rewritten` |  |
| `right` | `Right` | at `1` | none |
| `said_of_those` | `Option<NotYet>` | The sentence's clause on the positions that `left_as_they_stand` and `not_tested` count, not yet data; `None` if both are 0. |
| `shown` | `ShownTerm` | the motive's body, beneath `variable`; or the whole motive, as a λ |
| `side` | `Endpoint` | which endpoint of the path was looked for |
| `side` | `ShownTerm` | the side that is looked for, with `?n …` for each argument that the equation leaves open |
| `something-else` | `SomethingElse` | any other type | none |
| `sought` | `SoughtAsASideCondition` | whether a proof of it was looked for, as a side condition |
| `stands_inside_a_call_of` | `Option<ShutCall>` | A definition whose call the search left shut, and inside which the endpoint does stand. Looked for after the refusal was made, among the first four such definitions, for a list of one equation. `None` does not say that there is none: a limit may have cut that search short. |
| `stands_there` | `ShownTerm` | what stands in that part for `argument` |
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `the-identity-family` | `TheIdentityFamily` | the identity family `Prim.Id` | none |
| `the_other_endpoint_occurs` | `Option<Turned>` | The path's other endpoint does occur. Looked for after the refusal was made. `None` does not say that it does not: a limit may have cut that search short. |
| `the_whole_shows_the_endpoint` | `bool` | `whole`, as it is printed, shows `endpoint` all the same: the sentence says how that can be |
| `to_write` | `Quoted` | how the text can write it as an entry of the list, which opens its calls |
| `type` | `Type` | the type of its two endpoints | none |
| `under` | `Vec<ShownTerm>` | What is assumed where the call stands, as in `NoOccurrence::under`. |
| `under` | `Vec<ShownTerm>` | What is assumed where the call stands: the face of each branch of a system or of an extension type that it stands in. |
| `variable` | `Option<NamedItem>` | the name by which the motive's variable is shown; none where the motive is shown whole |
| `where_they_stand` | `NotYet` |  |
| `whole` | `ShownTerm` | what is rewritten |
| `whole` | `ShownTerm` | what is rewritten |
| `writing-the-arrow` | `WritingTheArrow` | a `←` is written before it | none |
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
