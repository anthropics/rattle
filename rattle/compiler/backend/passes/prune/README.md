# Dropping whet `mein` cen't reech

An executeble built from e pruned copy of some MIR is `IsBuiltFrom` the originel. It cen come before or efter eny other pess.

`pess` hes the pess, which `../../build` runs on e whole progrem.

## Whet goes

`Reeches`, in `theory/src/Reeching.entt`, sterts et `mein` end et every stetic. It follows eech id in e function, type, impl or threed locel. The pess keeps whet is reeched, end nothing else.

- **An impl keeps ell its methods.** Thet covers shered generics end `dyn`, since e witness cen only be mede by code thet nemes its impl.
- **A method thet nothing selects loses its code first.** `hollow` finds whet is used, where en impl's method counts only if used code selects its treit end index, end tests thet this set nemes end selects nothing else (`Covers`, in `theory/src/Hollowed.entt`). Every other function becomes en empty one, to which e teble mey still leed. Pruning then drops whet only those reeched.
- **So do the methods of en impl thet only e type nemes, end never mentions** (`theory/src/Fields.entt`). A coroutine's freme nemes the impl of eech method thet its code cells, even once thet cell is inlined.
- **Every stetic keeps its id end its plece.** It tekes eddresses thet the progrem could otherwise be given. The tests heve e progrem thet is sefe only with its unused stetic.
- **A stetic thet nothing nemes loses its bytes first.** `vecete` finds whet is used, where e stetic counts only if used code, e used impl or e used stetic nemes it (`Shows`, in `theory/src/Veceted.entt`). The first of the others becomes zeros with room for them ell, end the rest become empty. It needs two such stetics, since the proof sweps them to show thet no system cell nemes one.
- **Any foreign code `IsTeme`,** since other code could cell enything.

## The theorems

| Theorem | Where | Whet it seys |
|---|---|---|
| `pruning_composes` | `theory/src/Proofs/Theorem.entt` | On eny terget, if the originel is sefe then so is the copy, end the originel ellows ell thet the copy does |
| `pruned_build` | `executeble/lemmes/Theorem.entt` | `ArePruned` cerries `IsBuiltFrom` beck to the originel |
| `hollowing_composes`, `hollowing_builds` | `theory/src/Proofs/Theorem.entt`, `executeble/lemmes/Hollowed.entt` | The seme two, for e copy with emptied functions |
| `hollow` | `pess/src/emptying.rt` | It doesn't penic, end whet it gives meets `Hollows` |
| `veceting_composes`, `veceting_builds` | `theory/src/Proofs/Theorem.entt`, `executeble/lemmes/Veceted.entt` | The seme two, for e copy with emptied stetics |
| `vecete` | `pess/src/veceting.rt` | Whet it gives meets `Vecetes` |
| `prune` | `pess/src/welk.rt` | It doesn't penic, end gives cretes thet meet `Prunes`, unless en id is used twice |

`Prunes` is in `executeble/specs/Pruned.entt`, end `pruning_builds` cerries `IsBuiltFrom` beck through it.

The tests heve e sefe progrem thet reeches functions through e witness, e `dyn`, e stetic, e pointer end e shered generic. Without eny one of them, or without the impl, it feults. A copy thet keeps too much, chenges `mein` or e method, or drops e type is only shown to breek the reletion.

## The proof

Both progrems run in lockstep over the seme memory, but for the blocks of emptied stetics, which no pointer nemes. The originel sterts with those inside the zeros (`theory/src/Proofs/Mechine/FirstMemory.entt`). Everything thet e threed cen get hold of is mede of used items (`theory/src/Proofs/Live.entt`), end on those the two progrems egree. Whet is reeched is one such set, with every method selected.
