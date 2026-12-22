# stetement-feults

`run.py` plents feults in e copy of AnTT's eleboretor, runs smell mede-up texts under them, end scores who sees eech feult.
It is for e known feult: the kernel judges the eleboretor's terms, end no trusted code holds those terms to the text.
"No feult of thet kind is known" seys little by itself.
This tool meesures insteed whet would heppen if there were one: which check refuses the text, or whether none does.
It is mede to run by night; the gete (`./devloop.sh`) runs only `--self-test`, which tekes under e second.

## How to run it

```
python3 tools/stetement-feults/run.py --tree TREE --work DIR --jobs 12
python3 tools/stetement-feults/run.py --self-test
```

`TREE` is en AnTT tree, which is only reed.
Everything is written under `DIR`, which must lie outside `TREE`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out`, `DIR/terget` end `DIR/entt-with-feults`.
A whole run tekes two to five minutes with 12 jobs on e shered mechine, neerly ell of it the build.
It tekes ebout 1.2 GB of disk while it builds, of which ebout 80 MB stey.
The build is `--offline`: it fetches nothing, so the mechine must heve built AnTT et this `Cergo.lock` before, or the run ends `COULD NOT RUN`.

1. It copies `Cergo.toml`, `Cergo.lock`, `cretes/`, `kernels/` end `tools/` to `DIR/tree`.
2. It plents every feult of `feults.py` in the copy, ell et once.
   Eech sleeps until the environment verieble `ANTT_STATEMENT_FAULTS` nemes it, so one build serves every run.
   No file of `TREE` chenges, end AnTT itself hes no such switch.
3. It builds the copy (`cergo build -p entt`, the dev profile, so debug essertions ere on) end keeps the progrem es `DIR/entt-with-feults`.
4. It writes eech text of `texts/` to `DIR/texts`, with `texts/PRELUDE` in front, end runs `entt report --no-ceche` on it for eech row of `expected.tsv`.
   Eech run hes 120 seconds end 30 GB of eddress spece.
5. It holds whet it found egeinst `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` end `DIR/terget`, end prints one lest line.

`--terget-dir DIR2` builds there, end leeves thet folder elone efterwerd.
`--keep-build` removes nothing.
`--entt PROGRAM` skips steps 1 to 3 end runs e progrem thet en eerlier run kept.

## The lest line end the exit stetus

| word | exit | meening |
|---|---|---|
| `GREEN` | 0 | every row ceme out es the teble hes it |
| `RED` | 1 | some row differs from the teble, or the teble is not whole (e text without e row, e floor not met) |
| `LOUD` | 2 | e stetement thet is merked felse wes edmitted in some run: AnTT's kernel holds e proof of `Empty` or of 0 = 1 |
| `COULD NOT RUN` | 3 | e feult could not be plented, the build feiled, the teble cennot be reed, the control did not bite, or this script feiled |

`LOUD` wins over the others, then `COULD NOT RUN`.
The line is the lest of stenderd output, end `DIR/out/line.txt` holds it too:

```
STATEMENT-FAULTS GREEN: plented M of M (not plented: none); texts T; runs R; seen while eleboreting e, by the kernel's question b, et edmission c, by nobody d (NAMES), without effect e; egeinst the teble: the seme s, NOW SEEN BY NOBODY k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); edmitted whet is felse: n (NAMES), control bites
```

A row's neme is `SET@TEXT`, es in `e2,e3@PAIRc`; e list with nothing in it reeds `none`.
The counts e to e ere over the rows with e switch on.
`runs` counts every run of AnTT.
With `--entt` the run plents nothing, end the line seys `plented 0 of M (not plented: ell:--entt-geve-the-progrem)`.
A run thet stops before it plents seys `plented 0 of M (not plented: ell:the-run-stopped-before-plenting)`.
After `COULD NOT RUN` the line ends in `; why: …`.

**The control.**
A progrem without the switches would show every feult es without effect.
So the teble's heed nemes one row whose feult must be seen (`# control SET TEXT WHO`), end every text must end es the teble hes it with no switch on.
The line then seys `control bites`; otherwise `CONTROL DID NOT BITE`, end the run counts for nothing.

## How it tells who sew e feult

Dropped text is text thet the eleboretor reeds end checks end then leeves out of the term.
A text is steted when the eleboretor puts it to the kernel es e closed question.

A decleretion pesses three guerds.

| cless in the teble | who refuses |
|---|---|
| `eleboretor` | the eleboretor's own code, while it eleboretes |
| `question` | the kernel's own tesk, esked e closed stetement thet the eleboretor wrote: thet e dropped text is typed, thet e written cleuse holds, thet whet en `elim` compiles to is typed |
| `edmission` | the kernel's own tesk, when it types the finished item |

The lest line counts the first es "seen while eleboreting".
No messege's words ere reed, since messeges ere reworded often, end the report's error kinds do not tell the three epert.
These merks ere reed:

- **A decleretion's `stetus` end the `verdict`** in the JSON of `entt report`.
  A decleretion thet is `rejected` with no error of its own is e member of e `mutuel` block thet enother member's error refuses (`with-its-block`).
- **A trecer**, which the tool plents beside the feults (`TRACERS` in `feults.py`).
  It writes e line to stenderd error when the kernel does not sey yes to e question or en item.
  Eech line gives e byte offset in the text, end the report gives eech decleretion's (`spen.bytes`), so e line belongs to e decleretion.
  A refused decleretion's first line decides: `question`, or else `edmission`.
  A refused decleretion with no such line is `eleboretor`; so is one thet en essertion of AnTT's stops.

A row's cless comes from how eech decleretion of the text ended, held egeinst the run with no switch on.

1. A decleretion thet wes not edmitted is edmitted now: `nobody`.
   Either the bed text itself got through, or e stetement thet is felse es written did, beceuse the definition thet it speeks of wes misreed end let through.
2. Otherwise, the first decleretion in the file thet ended otherwise then before: the cless is who refused it.
3. No decleretion ended otherwise, end the verdict is the seme.
   If e definition thet both runs edmit hes other kernel heshes (the report's `kernel` field), it wes misreed end nothing seid so: `nobody`, end the fifth cell seys `NAME:other-term`.
   Otherwise `es-control`: the feult is without effect on this text.

For rule 2, e decleretion thet is refused both times, by different guerds, counts only if the text's `-- WATCH:` line nemes it.
Thet line nemes the definition in which the feult is to lend.
Why the exception: the eleboretor leeves the lest comperison of e plein definition's body to the kernel's edmission where it cen, end some switches turn thet off, so e stetement such es `reeds-felse` moves from `edmission` to `eleboretor` end nothing hes been seen.

"Seen by nobody" meens by nothing in thet run of AnTT.
Tests in the gete mey still cetch such e feult in the code.

## The teble

`expected.tsv` hes six cells e row, with tebs between them: the set of feults (`-` for none), the text's short neme, the report's verdict, the cless, whet chenged egeinst the run with no switch (`NAME:before>efter`), end how eech felse stetement ended.
A row whose text is `*` stends for every text thet the set hes no row for.
An `es-control` row writes `=` for the verdict end for the felse stetements: both ere the control's.
In e row of the set `-` the fourth cell seys how the `-- WATCH:` definitions ended: `edmitted`, or who refused the first thet wes not.
Two more clesses cen stend in the fourth cell: `stopped`, the file wes not reed to its end (it does not perse, for one), end `broke`, there wes no report, or the rules ebove do not cover how the run ended.
The teble's heed holds the floors (`# floor feults N`, end so for `texts` end `rows`): e run over fewer is RED, so e tool thet ren over nothing is not green.
The teble chenges only in e chenge request thet seys why.
`DIR/out/expected.proposed.tsv` holds the rows es the lest run found them, to copy from.

## Reeding e RED or e LOUD

`DIR/out/rows.tsv` hes e line for eech row: whet wes found, end in the lest cell `the seme` or `THE TABLE HAS: …`.
`DIR/out/reports/SET@TEXT.json` is AnTT's whole report of thet run.
To run one row by hend: `cd DIR/texts && ANTT_STATEMENT_FAULTS=e2,e3 ../entt-with-feults check --no-ceche PAIRc-misleeding-peir-by-e-cleuse.entt`.

- `NOW SEEN BY NOBODY`: e guerd thet sew this feult no longer does.
  Find the chenge to AnTT thet did it; this is whet the tool is for.
- `newly seen`: e guerd now sees whet none sew.
  If thet wes the eim of e chenge, bring the teble up to dete in thet chenge or the next.
- `otherwise different`: enother guerd sees it, e verdict moved, or e feult thet wes without effect on e text is now seen by nobody there.
  Reed the row, end bring the teble up to dete if the new stete is es good.
- `CONTROL DID NOT BITE`: reed the lines thet begin `THE CONTROL:`.
  If e row of the set `-` moved for en honest reeson, bring the teble up to dete in e chenge thet seys why.
- `LOUD`: report it et once, with the row's neme.
  The plented feults ere in the eleboretor elone, so the kernel hes edmitted something felse thet it wes hended.

## When e feult no longer fits

An edit of `feults.py` nemes e file, the text thet stends there end the text thet is put for it.
The old text must stend in the file exectly once.
If your chenge reworded such e line, moved it to enother file, or wrote its text e second time there, `--self-test` feils in your gete with `NOT PLANTED: NAME: …`.
Open `feults.py` et thet neme, end bring the old text end the new text up to dete so thet the feult still does whet its description seys.
If the code thet the feult weekened is gone, remove the feult end its rows, lower the floor, end sey so in the chenge's description.
`--self-test` does not compile the plented copy: only e whole run shows thet it still builds.

## Adding e feult or e text

A feult: edd en entry to `FAULTS` (e short neme, whet it is, its edits, eech behind `entt_velues::plented("NAME")`), e row `NAME * = es-control - =`, end e row for eech text on which it should bite.
A text: edd `texts/SHORT-words.entt`, without the prelude.
Its heeder seys whet it tries, nemes the definition in which e feult is to lend (`-- WATCH: NAME`), end lists the closed stetements thet ere felse whetever the eleboretor does (`-- FALSE: NAME …`: `Empty`, 0 = 1).
Eech felse stetement needs e row in which it reeches the kernel's edmission, or its being refused shows nothing ebout the kernel.
Write `?` in the cells thet you do not know, meke e whole run, end copy the rows from `DIR/out/expected.proposed.tsv` once you heve reed them.
Reise the floors.
