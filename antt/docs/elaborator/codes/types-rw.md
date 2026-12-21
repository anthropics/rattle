# The types of fields that `crates/antt-elab/src/elab/forms/rw.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Endpoint`

An endpoint of a path.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `left` | `Left` | at `0` | none |
| `right` | `Right` | at `1` | none |

## `IllTypedMotive`

A motive that the kernel refuses.

| Field | Type | What it is |
|---|---|---|
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `refusal` | `KernelsRefusal` |  |
| `variable` | `Option<NamedItem>` | the name by which the motive's variable is shown; none where the motive is shown whole |
| `shown` | `ShownTerm` | the motive's body, beneath `variable`; or the whole motive, as a λ |
| `occurrences` | `usize` | how many occurrences the variable stands in place of |
| `gave_up` | `bool` | the search for those of them that can be rewritten ran out of steps |
| `where_they_stand` | `NotYet` |  |
| `left_unsearched` | `Option<NotYet>` | what is said of the positions that the search left unsearched or untested, if there are any |
| `under` | `Vec<ShownTerm>` | What is assumed where the call stands, as in `NoOccurrence::under`. |

## `LeftOpen`

An argument that an equation of the list leaves open, by its place among those.

| Field | Type | What it is |
|---|---|---|
| `nth` | `u32` | which of them, from 1, implicit ones counted |
| `among` | `u32` | how many the equation leaves open |
| `named` | `Option<Box<NamedItem>>` | its binder's name, where known |

## `LooksLikeAnInstance`

A part of what is rewritten that looks like an instance of an equation's side, and is not known to be one.

| Field | Type | What it is |
|---|---|---|
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `whole` | `ShownTerm` | what is rewritten |
| `side` | `ShownTerm` | the side that is looked for, with `?n …` for each argument that the equation leaves open |
| `stands_there` | `ShownTerm` | what stands in that part for `argument` |
| `argument` | `LeftOpen` |  |

## `NoOccurrence`

A search for an endpoint of a path that found no occurrence, and what was found out besides.

| Field | Type | What it is |
|---|---|---|
| `tactic` | `NamedItem` | `rw` or `rw⁻¹`, by the name that `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `side` | `Endpoint` | which endpoint of the path was looked for |
| `endpoint` | `ShownTerm` | The endpoint that was looked for. It and `whole` are printed by one assignment of names, and with every implicit argument written if that is what tells them apart. |
| `whole` | `ShownTerm` | what is rewritten |
| `the_whole_shows_the_endpoint` | `bool` | `whole`, as it is printed, shows `endpoint` all the same: the sentence says how that can be |
| `under` | `Vec<ShownTerm>` | What is assumed where the call stands: the face of each branch of a system or of an extension type that it stands in. |
| `looked_inside` | `Vec<NamedItem>` | the definitions that the search looked inside, first opened first: the first five at most |
| `looked_inside_in_all` | `u32` | how many it looked inside in all |
| `left_as_they_stand` | `u32` | how many positions the search did not go into, since it does not search a shape such as a `box` |
| `not_tested` | `u32` | how many positions were searched inside and not tested themselves, since the search could not derive their type |
| `said_of_those` | `Option<NotYet>` | The sentence's clause on the positions that `left_as_they_stand` and `not_tested` count, not yet data; `None` if both are 0. |
