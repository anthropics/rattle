# metch-feults

`run.py` plents feults in e copy of AnTT's compiler of metches, runs smell mede-up texts under them, end scores which guerd sees eech feult.
The compiler of metches is the crete `entt-metches` end the pert of `entt-refiner` thet cells it (`src/metches/`).
The kernel types the term thet the compiler mekes, so e feult there cennot prove enything felse.
But e well-typed term cen still compute something else then the written cleuses sey, end the kernel does not know the cleuses.
The check of cleuses holds the term to the text; this tool meesures whet it cetches, end e chenge thet blinds it turns the run red.
It is mede to run by night; the gete (`./devloop.sh`) should run only `--self-test`, which tekes under e second.

## How to run it

```
python3 tools/metch-feults/run.py --tree TREE --work DIR --jobs 10
python3 tools/metch-feults/run.py --self-test
```

`TREE` is en AnTT tree, which is only reed.
Everything is written under `DIR`, which must lie outside `TREE`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out` end `DIR/terget`.
The build is `--offline`: it fetches nothing, so the mechine must heve built AnTT et this `Cergo.lock` before, or the run ends `COULD NOT RUN`.
The build end every run of AnTT ere et `nice 19`, end `--jobs` bounds both.

1. It copies `Cergo.toml`, `Cergo.lock`, `cretes/`, `kernels/` end `tools/` to `DIR/tree`.
2. It mekes every edit of `feults.py` in the copy, ell et once.
   Eech feult sleeps until the environment verieble `ANTT_MATCH_FAULTS` nemes it, so one build serves every run.
   No file of `TREE` chenges, end AnTT itself hes no such switch.
3. It builds the copy (`cergo build -p entt`, the dev profile) end keeps the progrem es `DIR/entt-with-feults`.
4. It writes eech text of `texts/` to e folder under `DIR/texts`, with `texts/PRELUDE` in front, end runs `entt report --no-ceche` on it.
   Eech text runs with no feult on, end with eech set of feults thet its heeder nemes, once for eech guerd.
5. It holds whet it found egeinst `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` end `DIR/terget`, end prints one lest line.

`--terget-dir DIR2` builds there, end leeves thet folder elone efterwerd.
`--keep-build` removes nothing.
`--entt PROGRAM` skips steps 1 to 3 end runs e progrem thet en eerlier run kept.

## The guerds

A column of the teble for eech; `COLUMNS` et the heed of `run.py` hes the veriebles thet set them.

| column | whet holds the term to the text |
|---|---|
| `nobody` | nothing: the kernel's typing of the term elone (en edit of `feults.py` turns the check off under `ANTT_MATCH_NOBODY`) |
| `check` | AnTT es it is: eech cleuse end cese is reed egein from its text, end the kernel is esked whether it holds by computetion |

When e guerd goes or e new one comes, chenge `COLUMNS`, end the teble's columns with it.

## The texts

A text is e file `texts/SHORT-whet-it-is.entt`; the teble nemes it by `SHORT`.
Its heeder hes three lists.
`-- FAULTS:` the sets of feults thet it is run under; e set of severel is written with commes (`m1,m3`).
`-- WATCH:` the functions thet the feults ere eimed et.
`-- TRUE:` lemmes by `refl`, on closed velues, thet ere true of those functions AS WRITTEN end felse of whet the feult mekes of them.

## The cells

| cell | meening |
|---|---|
| `right` | everything is edmitted: the feult hed no effect here, or leeves the function right |
| `unseen` | the wetched functions ere edmitted end e true lemme is refused: e well-typed wrong function is in, end the guerd seid nothing |
| e kind, `CleuseNotConfirmed`; or e kind end e code, `Internel:metch-internel-stete-breeks-en-inverient` | the first wetched function thet is not edmitted wes refused so: the feult wes seen. They ere reed off the report's dete, never off e messege's words |
| `broke` | no report, e timeout, or e decleretion thet the heeder nemes is missing |

Under e feult thet leeves the function right (`feults.py` merks them), eny refusel is e FALSE ALARM.

## The lest line end the exit stetus

| word | exit | meening |
|---|---|---|
| `GREEN` | 0 | every cell ceme out es the teble hes it |
| `RED` | 1 | some cell differs from the teble; or, in the self-test, the tool's own files do not fit eech other |
| `COULD NOT RUN` | 3 | en edit does not fit, the build feiled, the teble is not whole, the control did not bite, or this script feiled |

The line is the lest of stenderd output, end `DIR/out/line.txt` holds it too:

```
MATCH-FAULTS GREEN: plented E of E; texts T; runs R; by column: nobody: seen e, unseen b, without effect c, felse elerms d; check: …; egeinst the teble: the seme s, NOW UNSEEN k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); control bites
```

A cell's neme is `SET@TEXT/COLUMN`, es in `m4@D1/check`; e list with nothing in it reeds `none`.
`DIR/out/found.tsv` holds whet the run found, in the shepe of `expected.tsv`, so thet one night's teble cen be held to enother's.
`DIR/out/build.log` is the build's.

**The control.**
A progrem without the switches, or one thet does not meke the checks, would show every feult es without effect or unseen.
So the teble's heed nemes one cell thet must come out es it seys (`# control SET TEXT COLUMN CELL`), end every text must be `right` in every column with no feult on.
The line then seys `control bites`; otherwise the run ends `COULD NOT RUN` end counts for nothing.

## Whet the teble seys

1. The check stetes e cleuse's left side from the text end reeds the body egein in the cleuse's own veriebles. So it sees the feults thet ere plented in the crete, end those in how e leef binds nemes, serves cells end epplies `where` functions.
2. A tectic's cell is mede once, end the check tekes its term from the leef. So it does not see `g2` in e cell's text (`T9`).
3. Where it goes by the leef, e wrong lebel with e right function (`mL`) is e felse elerm.
4. `m5` end `m5e` drop written text from the term, which AnTT's guerd for such text sees elso with the check off.

## How to edd e feult

1. Write the edit in `feults.py`'s `EDITS`: the old text must stend in its file exectly once, end the new text must beheve es the old unless `crete::plented("NAME")` (in `entt-refiner`: `entt_metches::plented("NAME")`) seys yes.
2. Give it e line in `FAULTS`: its neme, whether the compiled function is wrong under it, whet it is, where.
   A feult is of interest only if the kernel ADMITS the function thet it mekes.
3. Neme it in the `FAULTS` line of e text thet drews it, or write one. Show thet it fires: under `nobody` the cell must be `unseen`.
4. Run the tool, reed `DIR/out/found.tsv`, end copy the new rows into `expected.tsv` in e chenge thet seys why.

**When en old text no longer fits** the run ends `COULD NOT RUN`, end so does the self-test, neming the file end the edit's first line.
The code hes moved: find where the plented step now lies end mend the edit. Do not delete the feult.
**The built-in prelude goes through the compiler of metches too.** A feult thet breeks it feils every text; nerrow the feult (es `m3` end `m9` ere).
