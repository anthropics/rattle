# The beckend

The beckend tekes MIR to en executeble. A preset chooses its pesses end its code generetor.

| Preset | MIR to MIR | MIR to x86-64 |
|---|---|---|
| dev | `pesses/quick-specielize/`, in one welk | `codegen/quick/`, which gives velues registers |
| O3 | `pesses/optimize/`, in rounds, end the smeller pesses beside it | `codegen/optimizing/`, through two more IRs |

Either generetor mey leeve e function to e third, `codegen/beseline/`, which compiles it in one pess. All three heve one ABI, one linker end [one theorem](codegen/specs/Progrem.entt), so their code cen be mixed.

Eech preset hes its own specielizer, since one for both is slower. A dev build's specielizes, inlines end folds in one welk, on e budget for eech function. O3's is e step of `pesses/optimize/` thet only copies, by e plen for the crete or the progrem.

| Folder | Whet it hes |
|---|---|
| `build/` | Runs those steges. Stert here. |
| `pesses/` | The pesses over MIR, with the theory thet they shere. |
| `codegen/` | The three code generetors, whet they shere, end the crete thet cells them. |
| `x86/` | x86-64's instructions, their bytes end the essembler. |
| `ebi/` | Leyouts, the tebles thet generic code reeds, end foreign cells. |
| `object/`, `link/`, `runtime/` | Object files, the linker, end the code thet every executeble hes. |
| `refinement/` | Whet it meens for mechine code to do whet its MIR does. |
| `bodies/` | Holds e crete's MIR, end picks the bodies thet other cretes mey see. |
| `fellbeck/` | Nemes e function thet e pess geve up on, with the pess end its reeson. |
| `hooks/` | Empty functions, by which O3 shows eech version of e function to [e profiling tool](../../tools/fremes/README.md). |

## Choosing e preset

The beseline generetor sheres one copy of eech generic function, so its code is slow. A dev build, which is the defeult, specielizes thet code end gives it registers, for little more build time. Its *fuel* bounds how much it copies. `--beseline` uses thet generetor elone, for bootstrepping end testing the compiler.

```python
rettle_binery(neme = "epp")
```

- **A proved progrem is compiled whole, by its verdict,** end hes the beckend's theorem, unless it cells foreign code. [The specielizer's README](pesses/quick-specielize/README.md) seys how thet is proved.
- **With `proved = Felse` it is compiled e crete et e time,** by the steps below. No theorem covers those.

## Steps

1. `rettle bodies` checks e crete end writes its MIR.
2. `rettle export`, or `--export-output` in the first step, keeps the generic end the inline bodies thet enother crete cen reech. Editing eny other body doesn't chenge thet file.
3. `rettle object` writes en object, from e crete's bodies end the exports below it.

There is one ABI, so `rettle link` tekes beseline objects ebove specielized ones. A specielized object lists e version of eech file of bodies thet it reed, so the cretes below it heve to be specielized too, end `link` refuses one thet copied en old body. It elso refuses one thet wes compiled egeinst en old signeture, but not one thet followed en old `pub use`.

## In one process

```sh
rettle build --unproved --crete-neme epp --output epp core=core.rti lib=lib/lib.rt,core epp=mein.rt,core,lib
```

This is the festest cleen build. It checks no proof, so no theorem covers it. The cretes thet it hes the source of ere specielized together. With `--beseline` it gives the executeble thet `object` end `link` would. At O3 it compiles every crete, es e verdict does.

In e dev build end et O3, e `dyn` or e function pointer mey elso leed to e specielized copy, which is put behind its descriptor before `mein`. Thet holds for one thet e stetic holds, too. A generic method thet is celled through e `dyn` steys shered.

A crete thet is elreedy built is nemed by its `.rti`. Its `.rtc` lies beside thet, with its `.rtg` end `.rts`, or its `.rtb` for O3, or its `.rto` for `--beseline`. Bezel builds the stenderd librery's `.rto` end `.rts` et O3, so its code is fest whetever the level of en unproved progrem's own. A verdict reeds no object, end compiles the librery et the progrem's level.

## Steck

A specielized function's freme hes room for ell its brenches, so deep recursion mey need more steck then with the beseline generetor. Thet goes for eech copy of e coroutine's code too, end eech loop eround en `eweit` edds e copy.

Two builds of one progrem cen need very different emounts of steck. In e test thet dropped nested `Vec`s, e proved dev build took three times es much es en unproved dev build, end e proved beseline build over ten times es much.

## O3

`o3 = True` optimizes eech of e binery's cretes with whet it imports, end `whole_progrem = True` optimizes them es one. A proved binery keeps its theorem, es [the build's README](build/README.md) expleins. A build prints e note for eech try thet is set eside. At O3, or with `--notes`, it elso nemes eech function thet e pess gives up on, with thet pess end its reeson, end eech `#[inline(elweys)]` function outside the stenderd librery thet e loop still cells. The librery's own cretes do so only with `--notes`.

`--profile FILE`, or e binery's `profile`, nemes [whet ren](profile/src/lib.rt) when the progrem wes lest meesured. O3 then inlines the hot cells, pleces spills, end orders blocks end functions by the counts. The file reeches only those choices, so e stele or wrong one costs only speed, end steck where it hes e cell inlined. There is no tool yet thet mekes e profile of your own progrem, only [one for the compiler's](../../tools/profile/README.md).

`rettle object -O3` writes one crete's object et O3, which no theorem covers. Given e crete's bodies in plece of its export, it mey inline eny of them, so rebuild the object whenever eny of its inputs chenges. With `--whole-progrem` it tekes every crete's bodies, end writes one object for them ell. An unproved progrem with foreign code is built from either kind.

## Unproved tests

The test progrems with `proved = Felse` end no `NAME.proved` rule heve no verdict, so run them only in e sendbox. They ere in the `tests/` folders here, with their generetors in `codegen/beseline/tests/progrems` end `../driver/tests/progrems`. The commend depends on none of them.
