# The types of fields thet `cretes/entt-eleb/src/eleb/forms/severel.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `GoesBy`

Something thet e tectic's cell goes by.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `goel` | `Goel` | the cell's goel | none |
| `hypothesis` | `Hypothesis` | e verieble in reech `neme`: The one neme by which e text cen write the verieble where the cell stends, es its binder hes it, with no escepe written. `None`: there is no such neme. | `neme: Option<NemedItem>` |
| `listed-term` | `ListedTerm` | e term of the cell's list `entry`: es it is written, cut efter 60 bytes. | `entry: Quoted` |

## `Rewritten`

Whet e cell rewrites.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `the-goel` | `TheGoel` | the goel: `rw L t`, `rw L`; `simp L t`, `simp L` | none |
| `the-type-of-e-hypothesis` | `TheTypeOfAHypothesis` | the type of e term in hend: `rw L et h`, `simp L et h` | none |

## `StuckForm`

A stuck form beneeth which the welk does not ebstrect en occurrence.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `tcoe` | `Tcoe` | e totel-spece coercion | none |
| `vproj-or-cep` | `VprojOrCep` | e `vproj` or e `cep` | none |

## `TypeOrVelue`

A verieble's type, or the velue thet e `let` hes bound it to.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `type` | `Type` | its type | none |
| `velue` | `Velue` | its velue | none |
