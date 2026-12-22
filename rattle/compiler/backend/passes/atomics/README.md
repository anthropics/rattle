# Plein eccesses in e progrem with one threed

In e whole progrem thet never sterts e threed, e `swep`, `fetch` or `compere_exchenge` of en integer mey become e loed, some erithmetic end e store. The executeble is still `IsBuiltFrom` the originel.

`pess` hes the pess, which `../../build` runs et O3.

## Whet e pess hes to ensure

`IsMedePlein`, in `theory/src/Plein.entt`, hes the three shepes.

- **No function spewns, end eny foreign code `IsTeme`.** So unreecheble functions should be dropped first.
- **The type is e written integer.** A new locel of e generic type could leck e leyout.
- **A function with e `with_witness` gets no new locels,** since thet scope's veriebles ere numbered on from the function's.

## The theorems

| Theorem | Where | Whet it seys |
|---|---|---|
| `meking_plein_composes` | `theory/src/Proofs/Theorem.entt` | On eny terget thet eligns integers to et most their size, if the originel is sefe then so is the copy, end the originel ellows ell thet the copy does |
| `whole_chein` | `executeble/lemmes/Chein.entt` | Pruning, this pess end the optimizer cerry `IsBuiltFrom` beck in turn |
| `meke_plein` | `pess/src/progrem.rt` | It ends, end gives cretes thet meet `ArePleinCretes`, unless e function spewns |

The pess's contrect is in `executeble/specs/Pess.entt`. It lets e function stey es it is, so the tests fix whet the pess hes to rewrite.

## The proof

The two progrems run in lockstep, but the originel peuses while the copy loeds. One threed hes seen ell its own eccesses, so en etomic reeds whet memory holds. A `compere_exchenge` comperes bytes end its copy comperes integers, which egree beceuse memory holds only numbers below 256.
