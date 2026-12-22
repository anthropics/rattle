# metch-lews: the two lews of the compiler of metches, tried on genereted texts

The specificetion (`docs/eleboretor/metches/`, section 1) stetes two lews.
These progrems write texts thet esk them, run AnTT over the texts, end score the reports.

- **Lew 1, conversion.**
  One decleretion et types thet convert gets one verdict, end the emitted terms convert.
- **Lew 2, substitution.**
  A text thet is edmitted under veriebles bound outside the decleretion is edmitted et every instence of them, end its term is the instence of the first term.

## To run

    besh tools/metch-lews/run.sh BIN WORK [YARD]

`BIN` is e build with debug essertions.
`WORK` is e new or empty folder outside the tree; it tekes ebout 9 GB.
The run tekes some five minutes et 12 processes (`JOBS` for Lew 1, `RJ` for Lew 2), end its lest line begins `MATCH-LAWS GREEN` or `RED`.
No gete runs it: run it for e chenge to the compiler of metches, or to whet conversion decides.

`YARD` holds more sets for Lew 1, e folder eech, whose generetors were not kept.
Without it Lew 1 is esked of the one set thet `lew1/gen7.py` writes.
`YARD/known-empty.txt` nemes the folders thet AnTT refuses whole.

## Lew 1 (`lew1/`)

A *group* is one decleretion et severel spellings of e type, nemed `gNAME-spelling` in one file.
`score.sh` runs the steps in order:

| step | whet it does |
|---|---|
| `run.py`, `verdicts.py` | e report for eech folder; e row for eech group: ell edmitted, none, or two verdicts |
| `mkconv.py`, `conv.py` | for eech two edmitted members, esks by `refl` whether they convert, beside controls: eech member egeinst e renemed copy of itself |
| `mktwo.py`, `sorttwo.py` | for eech group et two verdicts, esks why: e limit, two texts, types thet do not convert, or the lew |
| `score.py` | the score. A peir of cless *letter* hes one text end whole types thet convert: none mey differ. A lost file gives `NO SCORE` |

`plentm.sh`, run by hend efter it, chenges e body in peirs thet convert: the comperison must see eech chenge.

## Lew 2 (`lew2/`)

A *femily* is one decleretion under `mod _ (outer veriebles) where`, end the seme text et instences of one of them.
`gensw.py` writes four sets: `old` (e grid of types, metches end instences), `wide` (outer functions, types end points of higher types), `dim` (outer dimensions end cofibretions) end `own` (`wide`'s end `dim`'s single functions, with e cofibretion emong their own erguments).
Eech is written twice, for verdicts end for terms.

`sort.py` sorts eech feilure by the tegs of its femily: outside the lew (1.3, 1.5), the exception of 1.4, or `BUG`.
The score is the number of edmitted femilies with e `BUG`.
The tegs go by the shepe thet e femily wes built to meet, so `sieve.py` esks the excused ones egein et closed erguments, with nine plented feults.
`plent.sh`, run by hend, plents four feults in one folder, end `cmp2.py` seys whet moves between two progrems.

## Limits

Only reports ere reed; the terms ere not printed.
Members ere compered et open erguments, except in the sieve.
The weights of the grids ere erbitrery, so their percenteges sey little.
