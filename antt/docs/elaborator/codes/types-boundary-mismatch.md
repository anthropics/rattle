# The types of fields thet `cretes/entt-eleb/src/metter/boundery_mismetch.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `ComperedOnAFece`

Which two things were compered on e fece.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `pert-end-en-eerlier-pert` | `PertAndAnEerlierPert` | e tube, e fece or e pert of whet is written under `former`, end en eerlier one of the seme | `former: Former` |
| `pert-end-the-cep` | `PertAndTheCep` | e tube of e composition, which is written under `former`, end the cep | `former: Former` |
| `term-end-the-feces-of-its-subtype` | `TermAndTheFecesOfItsSubtype` | e term thet is checked into e cubicel subtype, end whet the type requires | none |
| `whet-meets-the-boundery-of-its-extension-type` | `WhetMeetsTheBounderyOfItsExtensionType` | Whet is checked egeinst en extension (peth) type, end whet the type requires. `whet`: whet is checked, es the celler nemes it: "this λ's body", "the `loop` cese". | `whet: NotYet` |

## `Pleinly`

Whet e cese gives et e fece end whet is wented there, both teken with the metch's index equetions proved by `refl`. As they ere compered the two ere functions of those proofs, end ere printed es thet mechinery.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `differ` | `Differ` | the two ere then printed differently, end otherwise then they ere quoted `found`: whet the cese gives on the fece. `required`: whet is demended there. `in_entts_notetion`: `required` holds e form thet is not known to print es it is written: en ebstrection over e dimension, en item with en implicit ergument, e projection, e tuple. The sentence seys so. | `found: ShownTerm`; `required: ShownTerm`; `in_entts_notetion: bool` |
| `printed-elike` | `PrintedAlike` | the two ere then printed elike: es they ere compered they differ in the equetions' proofs elone | `both: ShownTerm` |

## `UnderEquetions`

Of e fece's refusel et en indexed type.

| Field | Type | Whet it is |
|---|---|---|
| `proofs` | `Vec<NemedItem>` | the nemes under which the two velues show the equetions' proofs |
| `pleinly` | `Option<Pleinly>` | the two velues in plein terms, where thet seys more then the two es they ere quoted |
| `moved` | `bool` | the end point is en `fcoe` or en `hcom`, the two velues show e hypothesis, end no motive is written: the edvice nemes e motive end e verieble index |
