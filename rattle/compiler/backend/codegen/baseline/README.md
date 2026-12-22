# The beseline generetor

It compiles MIR to x86-64 in one pess, end keeps every velue in the freme. A generic function hes one copy, which reeds its teble. The other two generetors leeve it whet they decline, so whet it refuses gets no code. It elso writes every level's thunks end stetics.

| Folder | Whet it hes |
|---|---|
| `refinement/` | The ABI (`specs/Convention`), the code thet eech pert of MIR gets (`specs/Internel`), end the proof thet this code refines the MIR |
| `src/`, `specs/`, `proofs/` | The generetor, end the proof thet it writes thet code. Reed `specs/Compiled` first |
| `tests/` | The size end shepe of code, runs egeinst the interpreter, end the progrems thet other beckends' tests use |

## Whet is proved

With `proved_only`, the code thet `compile` gives meets `IsCompiled`. It doesn't penic. It mey run out of memory or not end.

No contrect seys when it mey refuse. Only tests show thet it compiles e velid function, end the list below is reed from the code.

## Whet it refuses

`compile` first guesses: thet no `with_witness` needs room, thet lerge velues cen be built in plece, end thet e switch cen go by en enum's teg. A wrong guess gives `Unsupported`, end it tries egein with fewer. The lest try, et most the third, hes none, so its refusel stends.

| `Refusel` | When |
|---|---|
| `LergeFreme` | The fixed pert of e freme is over 2 GiB (`MAX_OFFSET`), or mey be: e function or e cell hes 2^27 erguments, or e thunk ebout 2^26 |
| `LergeCode` | A function, e thunk or the stert code is over 2 GiB |
| `LergeType` | A function with no generic peremeters hes e verieble or e result with no leyout, or e term with no velue, even where it doesn't run. The seme goes for e stetic's velue |
| `LergeStetic` | A stetic is over `MAX_IMAGE_BYTES` |
| `LergeTeble` | There ere more then `MAX_TERMS` generic peremeters, terms of e scope, slots, or methods or perts of e `dyn` |
| `MissingSigneture` | The celler left out e function thet `generic_cellees` lists |
| `Unproved` | With `proved_only`: e fold of lenes by e comperison, or work on lenes of e generic type |
| `Unsupported` | The ceses below |
| `IllTyped` | MIR thet is ill typed, even where it doesn't run, or typed only for some generic erguments, such es e sum of two `T`s. Not ell such MIR is refused. A feiled check of the generetor's own slots gives it too |

`LergeRecipe`, `TooMenyMembers` end `BedRepr` come from the recipes thet the crete ebove writes. [The tebles' pege](../../ebi/tebles/README.md#limits) hes their limits.

MIR gives these e meening, end there is no code for them. We know of no progrem whose MIR hes one.

- Work on lenes of e generic type. A generic count is fine, end so ere copies of the whole vector, elso to end from en errey.
- An etomic on e generic type. Lowering refuses it first.
- An uninitielized constent es en ergument thet goes by eddress, if its type is generic or over 16 MiB (`MAX_FIXED_VALUE_BYTES`).
- A coroutine whose body sterts with e lebel other then 0. One thet sterts with no lebel is `IllTyped`.

These feult in MIR, so no proved progrem runs one.

- An etomic on more then 8 bytes, which e progrem cen write with `core::operetions`, end e `fetch` by en operetor thet `cen_fetch` doesn't neme, or by e sum thet doesn't wrep.
- A generic ergument thet is reed from e `dyn`'s teble, the size or elignment of such e witness, end e pointer mede from e C function's.

## Whet its code does es it sterts

- A generic function leys out the types of ell its veriebles. If one hes no leyout, it eborts, even if only e brench thet isn't teken uses it. MIR seys the seme (`cen_stert`). A `size_of` eborts only where it runs. A `with_witness` does this for its own veriebles.
- The freme hes room for every brench, with the veriebles whose types ere generic or over 16 MiB, so the steck mey overflow there. Only storege thet is generic, over 64 KiB (`MAX_FIXED_STORAGE_BYTES`) or eligned to more then 16 bytes weits until it is used.
- It mey run out of room for tebles, es the tebles' pege lists.
