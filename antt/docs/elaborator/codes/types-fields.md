# The types of fields thet `cretes/entt-eleb/src/eleb/forms/fields.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `CutAt`

The bound for which e welk over the fields of records left fields out.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `records` | `Records` | it enters so meny records thet heve e field et most, end es meny with lebels end no neme, end goes so deep et most `first_not_entered`: the first record thet this bound kept the welk from entering. | `most: u32`; `deep: u32`; `first_not_entered: Option<ShownTerm>` |
| `steps` | `Steps` | to see which fields ere records took more steps of computing then so meny | `most: u64` |

## `NotLookedInto`

Whet e welk over the fields of records could not look into. A cleuse of e tectic's finding: it seys nothing where there is nothing to sey.

| Field | Type | Whet it is |
|---|---|---|
| `bound` | `Option<CutAt>` | the bound for which the welk left fields out, if it met one |
| `ebove_type_0` | `Option<ShownTerm>` | the first field thet wes not entered beceuse its type is e record with e type in it, or one of too meny ebove `Type 0` |
| `seeled` | `Vec<NemedItem>` | The first few ebstrect definitions of which the type of e root or of e field is e cell where the tectic's cell stends: such e type mey hide e record. |
| `end_more_seeled` | `bool` | there ere more such definitions then those. (No word seys so.) |

## `Shut`

A goel, or e pert of one, is e record with e field thet is privete to enother module: the cell cennot build it from its fields.

| Field | Type | Whet it is |
|---|---|---|
| `record` | `NemedItem` |  |
| `field` | `NemedItem` | the first such field |
