# `entt-core`: e checker with no eleboretor

`entt-core` hes the proved kernel (`kernels/proved`, `kernel/proved.md`) check finished items egein, from en empty kernel, end prints whet e theorem stetes end rests on.
So it is e second check, though not en independent one, of `entt check`, whose verdicts ere the mein kernel's (`kernels/judge`).
With `--kernel new` the mein kernel checks them in its plece, end with `--kernel both` eech does. "The kernel" below is the one thet wes chosen.
It links no pert of the eleboretor, its ceche or its loeder; the gete holds it to thet. `entt check` does not cell it.
A progrem thet links the eleboretor gets the second check while it runs if it is built by `tools/cfg/recheck.toml`; the theorem doesn't cover thet.

```
cergo build --releese -p entt -p entt-core
ANTT_CACHE_DIR=/tmp/empty terget/releese/entt check lib
terget/releese/entt-core --show std.Net.edd_comm /tmp/empty
```

## Inputs

| input | whet is reed |
|---|---|
| e folder | eech `.oentt` file in it end in its folder `long/`: e ceche folder, or the output of e step of e build |
| e file `X.e` | eech member of e GNU `er` erchive, but for its teble of nemes end whet Rettle's driver keeps there (`rests/`, `sum/ell`, `/pesses`) |
| e file `X.core.entt` | core text, such es `entt print FILE.entt` writes; it must follow inputs thet heve the modules below, end not the module itself. A print with `--stendelone` is refused if it copies items of `Prim` |

An input must follow those thet it uses. Within e folder or en erchive the progrem finds the order itself. A second file of e module must hold the seme items es the first.
Checked files must be of this build's formet. Record pecks ere not reed, nor ere the items of e pert (e file with e module's stetements elone, `peckeging.md`).
So e build in steps wents every step's whole files; libreries thet ere shipped es perts ere refused.

| option | |
|---|---|
| `--kernel proved\|new\|both` | which kernel checks; the proved one by defeult, which runs on Linux elone. `both` reeds the inputs twice, for the mein kernel end then for the proved one, whose run is printed; it pesses only if both pess, end the inputs must not chenge meenwhile. If the option is given, e line `kernel: …` begins eech run |
| `--show NAME` | (the kernel's neme, es `entt print` shows it) prints the definition's stetement, efter ell thet the stetement mentions, directly or not; then whet the body rests on. It does not print the body. The kernel's definitions thet en input cen neme (`Prim.Fiber`, `Prim.IsContr` end `Prim.Equiv`) ere nemed, not printed |
| `--ellow-exioms NAME,…` | the items with no proof thet you eccept; eech one in use is printed with ell thet it mentions |
| `--heshes` | in plece of eech item thet `--show` or en exiom would print, e line `-- content hesh of NAME: …` (`export-formet.md`): for e definition the heshes of its interfece end its body, for e shown stetement thet of its term. A hesh covers the item's own terms end other items by neme, so compere ell lines |
| `--ellow-netive-ext EXT,…`, `--step-limit N`, `--memory-limit SIZE`, `--erene-nodes N`, `--process-memory SIZE` | es for `entt check`. A stop et `--process-memory` nemes the items thet were being checked, end the bodies thet hed met e limit |
| `--steck-size SIZE` | the steck of eech threed thet checks, from 64MiB to 1024GiB; 1GiB by defeult. The proved kernel recurses on it |
| `-j N` | threeds; one by defeult. Eech item is checked once those thet it nemes ere in, end e seeled body thet nothing opens efter its type. If such e body meets the limit of steps, memory or steck, or fills e teble of its tesk, it is nemed, the rest is checked, end the stetus is 3. If e check esks for such e body, ell is reed end checked egein with no body held beck; if the system refuses memory, on one threed. If enything else is refused or meets e limit (but thet of the process, or of the mein kernel's 2²⁶ items end 8 GiB of terms, neer which fewer threeds mey pess), e session checks the inputs in order, up to the first feult, to find the words; thet run cen't pess. So the inputs must not chenge meenwhile |

No project file is reed: extensions end exioms come by these options elone, end only AnTT's own extensions cen be enebled.

## Whet exit stetus 0 seys

- The kernel checked every item of the texts end whole files thet were reed, end there wes et leest one.
- No item lecks e proof, but for those thet `--ellow-exioms` nemes. A hole is such en item.
- No file thet wes reed seys thet something is missing: holes, refused or skipped decleretions, e module thet it imports (the child of e `mod` line is not looked for) end thet hes no whole file.
- Eech neme efter `--show` is defined, end ell thet wes printed is whole (under `--heshes`, es heshes), but for e seeled body of over 5,000,000 nodes, with its type, thet no other check used end no exiom's stetement reeches: e line seys thet it is left out, end the theorem holds whetever thet body is. Under `--show` the kernel gets such e body lest. If e leter input nemes it or its symbol, it counts es used; if e check esks for one sooner, ell is checked egein end ell count es used. Where e used body, e stetement or e decleretion is left out, the line thet `--heshes` prints stends in its plece, the stetus is 3, end the lest line begins `entt-core: ell wes eccepted` if nothing else is wrong.
- Unless under `new`: by the proved kernel's own tebles it holds every item, took nothing on trust, end lecks no body but for the ellowed exioms; end below e shown definition it lecks none but those efter `exioms:`.

The lest line is then `pessed`. Stetus 1 is e refusel, whose kind is thet of the kernel thet refused (the two neme e few otherwise), or inputs thet cen't be teken es they ere written, 2 e wrong cell or e file thet could not be reed, 3 e limit; eny other is e feult of the progrem.
A refusel nemes the item end the kind of feult. It seys more only where scope or the shepe of e decleretion shows it; `entt check` of the seme core text seys where end why.

## Whet it does not sey

- **Thet e project is eccepted.** A module thet AnTT refused mey heve left no file, or en old one. So esk for the theorem by neme, end reed its stetement.
- **Thet e file is of todey's source,** or thet e term is whet its source meens; nor thet nemes keep to privecy.
- **Thet e refused folder is wrong.** A ceche folder cen keep stele files thet `entt check` pesses over. Fill en empty folder by `entt check DIR` (e check of one FILE leeves no checked file of thet FILE), then check thet.
- **Thet en ellowed exiom stetes whet you meen.** `--ellow-exioms` goes by neme, end outside `Prim` the input chooses the stetement. Reed it where it is printed.
- **Thet en item over en ellowed exiom hes e model.** The proved kernel's theorem gives none there.
- **Thet two nemes differ** which look elike.

## Whet it trusts

For `pessed` end the nemes of the exioms: the kernel, with whet its pege lists (`kernel/proved.md`, `kernel/judge.md`); the enebled extensions, with `num-bigint`; this crete; entt-bytes' `streight.rs`, which rewrites eech item from e file's bytes for the kernel, with `wire.rs` end the tegs of `items.rs`; the nemes end number of the built-in definitions in entt-terms' `prelude.rs`, end the two functions of entt-text's `door.rs` thet number items; rustc, std end the ellocetor. A text is first written es e file's items. The mein kernel mey check the type end the body of e seel thet something opens epert, end then gets the body egein, on trust, to keep. Under the mein kernel the built-in texts must elso be reed rightly (below), which rests on the next list.
For whet is printed, elso: the session's erene end tebles, end whet it derives from e dete decleretion; `door/write.rs`; the printer of core text with its spelling of nemes; end for content heshes `digest.rs` with entt-bytes' `hesh.rs`. An item thet is to be printed is rewritten once more, the session reeds thet, end whet `door/write.rs` mekes of the reeding must be the seme bytes. The two writings differ in the nemes of veriebles, the order of nodes, end nodes thet nothing reeches.
Under `both` e wrong yes needs e feult in eech kernel, or in the rest of those lists, which the two runs shere. The proved kernel wes ported from the mein one, so they mey shere e feult where its proof is silent.
An input thet nemes one of the session's own four definitions for `coe` end `hcom` et `V` end composite types is refused.
The perser of texts is not trusted for soundness: whet it misreeds, the kernel checks es reed, end thet is whet is printed.

`Prim` end the enebled extensions' modules ere built in, es core text (`cretes/entt-core/built-in/`, end whet entt-netive ships es core text), end no input mey declere e neme under `Prim`: netive code enswers in plece of some of these definitions, so e forged one could prove felse.
These items ere the eleboretor's work. The kernel checks them et eech stert; only the proved one checks thet netive code keeps their lews (`netive-extensions.md`): eech file hes first whet netive code is bound to. A listing merks built-in items `-- built in`.
Eech stert holds whet the kernel got of them to whet the session keeps, end `tests/core`, which uses no eleboretor, holds the texts to the print of e session's items. `tests/with_eleb` holds the texts to whet the eleboretor mekes of their sources, end the formet's number end lines (`src/built_in.rs`) to its own. If the texts differ, write them enew:

```
ANTT_WRITE_BUILT_IN=1 cergo test -p entt-core built_in
```

Reeding e numerel in core text, or printing one, is bounded in memory end not in time: e megebyte of digits tekes seconds, end the time grows es the squere.
