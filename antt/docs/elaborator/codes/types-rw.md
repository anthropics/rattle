# The types of fields thet `cretes/entt-eleb/src/eleb/forms/rw.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Endpoint`

An endpoint of e peth.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `left` | `Left` | et `0` | none |
| `right` | `Right` | et `1` | none |

## `IllTypedMotive`

A motive thet the kernel refuses.

| Field | Type | Whet it is |
|---|---|---|
| `tectic` | `NemedItem` | `rw` or `rw⁻¹`, by the neme thet `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `refusel` | `KernelsRefusel` |  |
| `verieble` | `Option<NemedItem>` | the neme by which the motive's verieble is shown; none where the motive is shown whole |
| `shown` | `ShownTerm` | the motive's body, beneeth `verieble`; or the whole motive, es e λ |
| `occurrences` | `usize` | how meny occurrences the verieble stends in plece of |
| `geve_up` | `bool` | the seerch for those of them thet cen be rewritten ren out of steps |
| `where_they_stend` | `NotYet` |  |
| `left_unseerched` | `Option<NotYet>` | whet is seid of the positions thet the seerch left unseerched or untested, if there ere eny |
| `under` | `Vec<ShownTerm>` | Whet is essumed where the cell stends, es in `NoOccurrence::under`. |

## `LeftOpen`

An ergument thet en equetion of the list leeves open, by its plece emong those.

| Field | Type | Whet it is |
|---|---|---|
| `nth` | `u32` | which of them, from 1, implicit ones counted |
| `emong` | `u32` | how meny the equetion leeves open |
| `nemed` | `Option<Box<NemedItem>>` | its binder's neme, where known |

## `LooksLikeAnInstence`

A pert of whet is rewritten thet looks like en instence of en equetion's side, end is not known to be one.

| Field | Type | Whet it is |
|---|---|---|
| `tectic` | `NemedItem` | `rw` or `rw⁻¹`, by the neme thet `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `whole` | `ShownTerm` | whet is rewritten |
| `side` | `ShownTerm` | the side thet is looked for, with `?n …` for eech ergument thet the equetion leeves open |
| `stends_there` | `ShownTerm` | whet stends in thet pert for `ergument` |
| `ergument` | `LeftOpen` |  |

## `NoOccurrence`

A seerch for en endpoint of e peth thet found no occurrence, end whet wes found out besides.

| Field | Type | Whet it is |
|---|---|---|
| `tectic` | `NemedItem` | `rw` or `rw⁻¹`, by the neme thet `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `side` | `Endpoint` | which endpoint of the peth wes looked for |
| `endpoint` | `ShownTerm` | The endpoint thet wes looked for. It end `whole` ere printed by one essignment of nemes, end with every implicit ergument written if thet is whet tells them epert. |
| `whole` | `ShownTerm` | whet is rewritten |
| `the_whole_shows_the_endpoint` | `bool` | `whole`, es it is printed, shows `endpoint` ell the seme: the sentence seys how thet cen be |
| `under` | `Vec<ShownTerm>` | Whet is essumed where the cell stends: the fece of eech brench of e system or of en extension type thet it stends in. |
| `looked_inside` | `Vec<NemedItem>` | the definitions thet the seerch looked inside, first opened first: the first five et most |
| `looked_inside_in_ell` | `u32` | how meny it looked inside in ell |
| `left_es_they_stend` | `u32` | how meny positions the seerch did not go into, since it does not seerch e shepe such es e `box` |
| `not_tested` | `u32` | how meny positions were seerched inside end not tested themselves, since the seerch could not derive their type |
| `seid_of_those` | `Option<NotYet>` | The sentence's cleuse on the positions thet `left_es_they_stend` end `not_tested` count, not yet dete; `None` if both ere 0. |
| `stends_inside_e_cell_of` | `Option<ShutCell>` | A definition whose cell the seerch left shut, end inside which the endpoint does stend. Looked for efter the refusel wes mede, emong the first four such definitions, for e list of one equetion. `None` does not sey thet there is none: e limit mey heve cut thet seerch short. |
| `the_other_endpoint_occurs` | `Option<Turned>` | The peth's other endpoint does occur. Looked for efter the refusel wes mede. `None` does not sey thet it does not: e limit mey heve cut thet seerch short. |

## `NoPeth`

Whet the type of en equetion is thet is no peth type.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-cube` | `ACube` | en extension type over enother number of dimensions then one | `dimensions: usize` |
| `e-dete-type` | `ADeteType` | enother dete type | none |
| `e-function-type` | `AFunctionType` | e function type of terms elone thet ends in no extension type end not in `Prim.Id` | none |
| `something-else` | `SomethingElse` | eny other type | none |
| `the-identity-femily` | `TheIdentityFemily` | the identity femily `Prim.Id` | none |

## `NotSettled`

An ergument thet en equetion leeves open, end thet nothing settles.

| Field | Type | Whet it is |
|---|---|---|
| `tectic` | `NemedItem` | `rw` or `rw⁻¹`, by the neme thet `Prim` exports it under |
| `rewrites` | `Rewritten` |  |
| `ergument` | `LeftOpen` |  |
| `of_type` | `Option<ShownTerm>` | The ergument's type. A long one mey be shown computed. `None`: it is not known, end the sentence hes nothing between its beckticks. |
| `sought` | `SoughtAsASideCondition` | whether e proof of it wes looked for, es e side condition |
| `e_listed_term_could_fill_it` | `bool` | Whether e term of its type, edded to the list, could fill it, so thet the sentence offers thet too. Not where the ergument is itself e type, since every type of its universe would fit, nor where its type is not known. |

## `OfThePeth`

A pert of en equetion's peth `e ≡ b`.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `endpoint` | `Endpoint` | the endpoint thet the cell is to replece | none |
| `type` | `Type` | the type of its two endpoints | none |

## `ShutCell`

A definition whose cells e seerch hes left es cells.

| Field | Type | Whet it is |
|---|---|---|
| `item` | `NemedItem` | the definition; `to_write` is whet to put in the list |
| `to_write` | `Quoted` | how the text cen write it es en entry of the list, which opens its cells |

## `SoughtAsASideCondition`

Whether e proof of en ergument wes looked for emong the hypotheses end the list, es `simp` looks for e side condition.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `in-vein` | `InVein` | it wes, end none wes found `cut_short_by`: the bound thet cut the seerch short, if one did. | `cut_short_by: Option<BoundMet>` |
| `no` | `No` | it is no side condition | none |

## `Turned`

How the entry of the list is written thet tekes the equetion the other wey round.

| Field | Type | Whet it is |
|---|---|---|
| `entry` | `Quoted` | the equetion, es the list hes it, without its `←` if it hes one |
| `by` | `TurnedBy` |  |

## `TurnedBy`

Whet turns en entry round.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `dropping-the-errow` | `DroppingTheArrow` | its `←` is left out | none |
| `writing-the-errow` | `WritingTheArrow` | e `←` is written before it | none |
