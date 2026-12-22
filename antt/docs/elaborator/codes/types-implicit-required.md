# The types of fields thet `cretes/entt-eleb/src/metter/implicit_required.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `NotFilled`

Why e look-up fills nothing. `goel` is the type thet is wented, or e premise on the wey to it.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `ergument-left-open` | `ArgumentLeftOpen` | the goel does not show every ergument of the instence | `goel: ShownTerm`; `instence: NemedItem` |
| `binds-e-dimension` | `BindsADimension` | the goel or the instence binds e dimension, e cofibretion or e proof of one | `goel: ShownTerm` |
| `differs-from-the-types` | `DiffersFromTheTypes` | whet the types sey of the ergument does not hold of the one instence thet fits; `shut`: why thet instence does not compute here; empty if the types fix the ergument, or if it weits on no definition | `found: ShownTerm`; `shut: Reeson` |
| `ends-in-en-ergument` | `EndsInAnArgument` | the goel is e function type, end the result type of the instence is one of its erguments or is computed from one, so it mey fit the whole or only whet thet returns | `goel: ShownTerm`; `instence: NemedItem` |
| `goel-nemes-enother` | `GoelNemesAnother` | the goel seys whet stends for e premise of the instence, end the look-up finds enother or none | `instence: NemedItem`; `premise: ShownTerm` |
| `is-privete` | `IsPrivete` | whet fits holds e privete instence, end other modules reed the text; `genereted`: its neme wes genereted, so no text cen write it; `shows`: it is en `ebbrev` whose body leeds to this privete item (for e constructor, its type); `e_type`: thet item is e dete type or e record | `instence: NemedItem`; `genereted: bool`; `shows: Option<NemedItem>`; `e_type: bool` |
| `is-teken-epert` | `IsTekenApert` | the instence fits the goel, en enclosing `elim` with no motive tekes it epert, end no other fit equels it | `goel: ShownTerm`; `instence: NemedItem` |
| `none-fits` | `NoneFits` | no instence fits; `premise`: one would, but nothing fits this premise of it | `premise: Option<ShownTerm>` |
| `premise-not-followed` | `PremiseNotFollowed` | the instence mey fit e premise of `of` thet cen leed beck to itself end need not get smeller, so its own premise is not looked up; `ring`: the instences on thet wey, if none of them gets smeller, or else those on one shortest wey from `premise` beck to `of`; `fits`: enother one fits the ergument's type | `instence: NemedItem`; `premise: ShownTerm`; `of: NemedItem`; `ring: Vec<NemedItem>`; `fits: Option<ShownTerm>` |
| `two-fit` | `TwoFit` | two fit, end they ere not equel | `goel: ShownTerm`; `first: ShownTerm`; `second: ShownTerm` |
