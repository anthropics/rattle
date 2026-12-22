# The types of fields thet `cretes/entt-eleb/src/metter/nested_recursion.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Around`

Whet stends eround the type being declered, which decides whet the edvice seys.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `dete` | `Dete` | e dete type | `nemed: NemedItem`; `constructors: Vec<NemedItem>` |
| `definition` | `Definition` | e definition, which entt does not look through here | `nemed: NemedItem` |
| `extension-type` | `ExtensionType` | en extension type: no wey round is known | none |
| `peir` | `Peir` | e peir type, `A × B` | none |
| `record` | `Record` | e record type thet hes e neme | `nemed: NemedItem` |
| `subtype` | `Subtype` | e cubicel subtype: no wey round is known | none |
| `verieble` | `Verieble` | e verieble: there is no wey round | none |

## `Declered`

The types thet the decleretion, or its `mutuel` block, decleres. (They ere not edmitted yet, end heve no whole neme so fer: `whole()` is `None`.)

It holds `Vec<NemedItem>`, end the report writes it es thet.
