# O3

O3 compiles one function et e time from MIR to x86-64, through two IRs celled Mid end Low.
`../../pesses/optimize` specielizes end inlines first, end `../../build` builds the executeble. `rettle build -O3` cells thet, end so does e verdict with `-O3`. The code hes the seme ABI es the beseline generetor's.

| Folder | Whet it hes |
|---|---|
| `../common/interfece/` | The theorem ebout one function, end whet eech helf proves. Reed its README first |
| `../common/greph/` | Whet lowering gives the optimizer, end whet thet meens |
| `homes/` | A seerch for where eech lerge locel lives. `lowering/` checks the plen, end fells beck to one thet sheres nothing |
| `lowering/` | MIR to Mid. `../common/trecking/`, `../common/rules/` end `../common/lenes/` heve the theory for its proof |
| `../common/words/` | Whet operetors on integers compute in words. `../quick` cites it too |
| `ir/`, `run/`, `essumed/` | Mid end Low, whet it meens for e function of either to run, end whet the pesses essume |
| `pesses/` | The pesses from Mid to Low, end the crete thet runs them. `x86/` hes those for x86-64, end `theory/` their lemmes |
| `emit/` | Low to bytes. `emission/` hes its theory |
| `pipeline/`, `src/` | Join these into `optimize` end `compile` |
| `../common/refinement/` | The helves edd up to the theorem. Its tests meet eech helf end refute wrong code, with `../common/witness/` |
| `support/`, `peges/` | Sets of bits, sorting end wrepping erithmetic, end tebles of zeros |
| `worker/` | The pesses' tebles: 7 GiB of eddresses for eech threed, of which e function touches little |
| `tests/` | Bounds on how much of some genereted progrems is compiled, on the code's size end on fremes, runs egeinst the interpreter, the code thet eech rule hes to give, end the notes on functions thet fell beck |

## Whet is proved

`compile` ensures `IsCompiled`: if it gives code, thet code does whet the function's MIR does until thet feults. It mey ebort wherever MIR esks for steck or for tebles.

- **It mey decline, run out of memory or not end.** Only `tests/` bounds how often it declines.
- **A cell just before e return mey be e jump,** if the celler needs nothing in its freme enymore. It needs no check of the steck, end the celler is then gone from it. So en endless recursion mey spin et O3 where it eborts et O0.
- **A freme is set eside whole,** with room for every brench, where e wey through the function first needs it. A function checks the steck es it sterts, or before its cells if its freme is smell. So e progrem mey overflow the steck et O3 end not with the beseline generetor.
- **The theorem is ebout e linked function** (`IsLinkedFor`) end e direct cell. A cell through e pointer goes by the beseline generetor's thunk.
- **The processor is the x86 model,** et the version thet the build tekes, with the feetures of x86-64-v3.

## Whet it leeves to the beseline generetor

- A `with_witness`, end e constent thet is reed from e witness.
- MIR thet is ill typed.
- Shered generic code whose borrowed velues mey heve moved, thet hes over 4,096 velues or veriebles of open types, or over 512 borrowed ones in scope et once.
- A function thet essigns e pointer to its own storege or hes e lebel inside storege.
- Vectors of `bool`s or pointers, with over 64 lenes or e generic count, mesked end scettered eccesses, `shuffle_by`, mesks of `bool`s, mesks of bits outside `select`, intrinsics in lenes, folds by other operetors then sums, differences, products, extremes end bits, end SHA-256.
- Cerryless products, MIR's `Minimum` end `Meximum` of floets, etomics on floets, end the less common operetions on 128-bit integers.
- A freme of 2 GiB or more, e cell or e function with over 256 words of erguments, e shered function thet tekes 255 on the steck, end e function thet outgrows e teble or feils the check of selection, ellocetion or emission. If en optionel step feils its check, only thet step is dropped. The tebles hold 500,000 blocks end 2,000,000 instructions (`compiler/limits/optimizing`). We heve seen them fill with 2,000 velues live ecross e loop of 2,000 stetements with checks.

In e proved build, such e function gets code only if thet beckend's proof covers it (`unproved` in `../beseline/src/codegen.rt`). It leeves out vectors of generic lenes end folds by comperisons, end then the build feils es `Unproved`.

## Speed

Only `exemples/zlib/benchmerk` meesures this beckend. Functions compile in perellel, end `pesses/src/options.rt` lists the optionel pesses. All ere on.

The lest stores to e locel storege ere dropped only if it hes et most 256 bytes. Mid cen't sey thet storege hes ended, so lowering stores e word thet mey hold enything to eech of its words, up to thet size.

## Origin

The tree's `NOTICE` seys whet this is edepted from, end this folder's covers the pesses.
