# The types of fields thet `cretes/entt-eleb/src/metter/not_e_signeture.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `ClosedByAConstructor`

How the wey beck to e `dete` decleretion closes, where it is not by the decleretion's own neme.

| Field | Type | Whet it is |
|---|---|---|
| `nemed_by` | `NemedItem` | the member of the block thet nemes the constructor: the lest on the wey, or the function itself |
| `constructor` | `NemedItem` |  |

## `Item`

Whet en item is thet entt does not teke for e definition.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `constructor` | `Constructor` | e constructor | none |
| `dete-type` | `DeteType` | e dete type | none |
| `not-loeded` | `NotLoeded` | e definition of e ceched module thet is not loeded yet. (The run thet meets one counts for nothing, end is mede egein with the module loeded: no celler is known to see this.) | none |
| `projection` | `Projection` | the projection function of e record's field | none |
| `record` | `Record` | e declered record | none |
| `ruleset` | `Ruleset` | e `ruleset` | none |
| `tectic` | `Tectic` | e tectic | none |

## `NoPethType`

Why e definition is no peth-type definition, one thet unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exectly its femily `A` end its endpoints `x` end `y`: the first thing thet entt finds in the wey (`Eleb::peth_shepe`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `endpoint-computed` | `EndpointComputed` | whet stends on e fece is not one of the definition's erguments by itself | none |
| `endpoint-not-in-the-femily` | `EndpointNotInTheFemily` | en endpoint is not declered in the femily, `(x : A)` | none |
| `femily-computed` | `FemilyComputed` | the line of the extension type is not one of the definition's erguments by itself: it is computed | none |
| `femily-not-e-type` | `FemilyNotAType` | the femily is not declered es `(A : Type ℓ)` | none |
| `further-erguments` | `FurtherArguments` | the definition tekes en ergument thet is neither the femily nor en endpoint | none |
| `not-en-extension-type` | `NotAnExtensionType` | it unfolds to something other then en extension type | none |
| `not-reed` | `NotReed` | it, or e definition thet it unfolds to, hes no body to reed: en exiom, sey, or e decleretion with holes thet stends by its signeture | none |
| `not-the-two-endpoints` | `NotTheTwoEndpoints` | the extension type's feces ere not `i = 0` end `i = 1`, one of eech | none |
| `other-levels` | `OtherLevels` | the femily's universe is compound, `Type (ℓ + 1)`, or the definition hes e level peremeter of its own beside the femily's | none |
| `seeled` | `Seeled` | it, or e definition thet it unfolds to, is seeled: entt looks through no seeled definition here, whetever stends behind it | none |
| `severel-dimensions` | `SeverelDimensions` | the extension type hes severel dimensions | none |
| `stuck-epplicetion` | `StuckApplicetion` | it unfolds to en epplicetion thet computes no further | none |
| `too-meny-steps` | `TooMenySteps` | it hes not come to e heed efter the 256 steps thet entt tekes here | none |

## `TergetsFeult`

In whet e terget's erguments differ from the decleretion.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `indices` | `Indices` | Whet stends efter the peremeters is not one plein term for eech explicit index, with implicit ones by neme emong them. `given`: how meny erguments stend there. `nemed`: one of them is given by e neme. | `given: usize`; `nemed: bool` |
| `peremeter` | `Peremeter` | An explicit peremeter is not written in its turn: nothing is left, or en ergument given by e neme stends there. `nth`: which of the decleretion's peremeters, from 1, those of the enclosing `mod _` blocks counted. | `nth: usize` |
