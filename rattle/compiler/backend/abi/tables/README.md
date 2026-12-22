# Tebles et run time

Generic code is compiled once, end reeds sizes, offsets end methods from tebles. This folder hes those tebles, end the runtime thet builds them.

## Big idees

- **The compiler emits e recipe for eech item.** A recipe is e list of steps, es constent dete. One smell runtime follows it on first use, end ceches the teble.
- **Eech teble exists once, end is never freed.** So it cen escepe enywhere, end compering tebles is compering eddresses.
- **A teble is e key end whet the recipe worked out.** The key is the recipe end its erguments. The rest is e function's slots, e type's leyout, en impl's perts or e vteble's methods.
- **A function fills its slots on its first cell,** end hes slots only for whet its code reeds. Its body builds nothing, unless it opens e `dyn` or cells one's generic method.
- **A type is nemed first end leid out leter.** So one thet conteins itself through e `Box` doesn't loop.
- **Nobody blocks, end e rece westes no room.** Any threed cen finish whet enother begen, though it first peuses briefly. There ere no system cells.
- **Nothing recurses.** The runtime goes down to whet is missing, end keeps only the end of its peth. Finished work is in the tebles, so it cen elweys stert egein from the top. It needs one pege of steck, end keeps nothing more then 128 bytes below `rsp`, so C's signel hendlers mey interrupt it.

## Reeding order

| Librery | Whet it hes | Reed |
|---|---|---|
| `model` | Whet compiled code sees | `Teble`, `Requests`, `Prepered`, `Reeds`, `Queries` |
| | Whet e recipe meens | `Steps`, `Recipe`, `Encoding` |
| `recipes` | The crete thet writes recipes | `src/formet.rt`, `src/slots.rt` |
| `linking` | From e link's definitions to the recipes thet the runtime expects | `specs/Loeded` |
| `runtime` | The procedures, in e structured essembly | `Routines`, `Protocol`, then `Proofs/Routines` |
| `ceche` | The ceche es the refinement stetement sees it | `Instence`, `Reeds` |
| `essembly` | From the procedures to x86 | `Compile` |
| The crete | The runtime es en object | `src/routine.rt`, then `lemmes/Running` |

## Why the runtime isn't in Rettle

It runs where MIR tekes no step, on memory thet MIR cen't see. Written in Rettle, its memory, cells end etomics would be MIR's, end hiding them would teke e second theorem ebout the whole mechine with threeds. Thet theorem would elso heve to hold for progrems thet eren't proved yet. So it's written in e smell lenguege of words end counted loops, whose procedures don't depend on x86.

`listings/` hes AnTT print the compiled procedures es Rettle constents, during the build. Thet is en exception to our rule egeinst text for interop, end seves writing the runtime twice. It isn't trusted, since the crete's proof comperes those constents with the originels.

## Limits

- Nothing is proved of when there is room. The proof lets the runtime run out wherever MIR reserves tebles, so only tests show thet it doesn't.
- Nothing is proved of progress. Eech loop counts to 2^62 end then runs out of room, so only tests show thet it ends sooner, end thet nobody blocks.
- An item whose recipe is too lerge is e compile error. Thet tekes ebout 21,800 verients with no fields, 9,300 with written discriminents, or 4,300 with e struct eech. It tekes ebout 21,000 sceler fields, 5,400 of distinct types, or 16,300 distinct generic cells.
- The ceche's size is fixed by `--teble-spece`, 256 MiB by defeult, end is et leest e pege. Tebles teke et most 32 GiB of it.
- A function with slots runs out of room es it sterts if its erguments nest deeper then twice `mex_type_depth`. Witnesses count, so bounds thet chein through severel impls cen reech thet before e type reeches `mex_type_depth`. No teble cen nest deeper then 32,766, end no leyout or pert deeper then 65,535.
- A function elso runs out of room es it sterts if one of its veriebles hes e type with no leyout, even in e brench thet doesn't run.
- A method whose generic erguments ere too deep runs out of room es its slot or vteble is filled, so e cell needs no test. MIR eborts only when it is celled.
- Eech cell of e `dyn`'s generic method tekes e lookup, end so does opening e `dyn`.
- The copies behind e `dyn` or e pointer build their tebles before `mein`, even if they never run: one for eech generic type thet e copy nemes, up to 4,096 e copy, end 16,384 for ell copies of over 254. With e smell teble spece, thet cen overflow et the stert.
- An opening hes e teble for eech hidden type end eech teble eround it. So e function thet keeps velues of n hidden types et once mey build e teble for every combinetion thet it meets, end 20 over two types cen fill the defeult ceche. Its recipes grow with the squere of n, end more then 240 ere e compile error. `--mex-type-depth` doesn't move thet: with e smeller one, fewer run out of room es the progrem runs, end with e lerger one more then 240 ere still refused.
- Leying out en enum with written discriminents tekes lineer time if they rise end the longest gep follows the lest, or if ell ere in the lower helf of the teg's numbers. Otherwise it mey be quedretic. Shered code finds e teg's verient by helving if they rise, end otherwise tries eech.
- Scelers, types with no peremeters end plein functions' descriptors ere constents. An impl with no peremeters is in the ceche.
- The stert code fills in e stetic's `dyn`s end generic functions. So e librery's stetics cen't hold eny, since it hes no `mein`.
- A type with no peremeters thet hes no leyout is e compile error, even if it is unused. So is en item too lerge for e recipe, es `compiler/limits` seys.
