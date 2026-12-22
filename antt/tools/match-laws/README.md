














    bash tools/match-laws/run.sh BIN WORK [YARD]
  A text that is admitted under variables bound outside the declaration is admitted at every instance of them, and its term is the instance of the first term.
  One declaration at types that convert gets one verdict, and the emitted terms convert.
# match-laws: the two laws of the compiler of matches, tried on generated texts
## Law 1 (`law1/`)
## Law 2 (`law2/`)
## Limits
## To run
- **Law 1, conversion.**
- **Law 2, substitution.**
`BIN` is a build with debug assertions.
`gensw.py` writes four sets: `old` (a grid of types, matches and instances), `wide` (outer functions, types and points of higher types), `dim` (outer dimensions and cofibrations) and `own` (`wide`'s and `dim`'s single functions, with a cofibration among their own arguments).
`plant.sh`, run by hand, plants four faults in one folder, and `cmp2.py` says what moves between two programs.
`plantm.sh`, run by hand after it, changes a body in pairs that convert: the comparison must see each change.
`score.sh` runs the steps in order:
`sort.py` sorts each failure by the tags of its family: outside the law (1.3, 1.5), the exception of 1.4, or `BUG`.
`WORK` is a new or empty folder outside the tree; it takes about 9 GB.
`YARD/known-empty.txt` names the folders that AnTT refuses whole.
`YARD` holds more sets for Law 1, a folder each, whose generators were not kept.
A *family* is one declaration under `mod _ (outer variables) where`, and the same text at instances of one of them.
A *group* is one declaration at several spellings of a type, named `gNAME-spelling` in one file.
Each is written twice, for verdicts and for terms.
Members are compared at open arguments, except in the sieve.
No gate runs it: run it for a change to the compiler of matches, or to what conversion decides.
Only reports are read; the terms are not printed.
The run takes some five minutes at 12 processes (`JOBS` for Law 1, `RJ` for Law 2), and its last line begins `MATCH-LAWS GREEN` or `RED`.
The score is the number of admitted families with a `BUG`.
The specification (`docs/elaborator/matches/`, section 1) states two laws.
The tags go by the shape that a family was built to meet, so `sieve.py` asks the excused ones again at closed arguments, with nine planted faults.
The weights of the grids are arbitrary, so their percentages say little.
These programs write texts that ask them, run AnTT over the texts, and score the reports.
Without it Law 1 is asked of the one set that `law1/gen7.py` writes.
| `mkconv.py`, `conv.py` | for each two admitted members, asks by `refl` whether they convert, beside controls: each member against a renamed copy of itself |
| `mktwo.py`, `sorttwo.py` | for each group at two verdicts, asks why: a limit, two texts, types that do not convert, or the law |
| `run.py`, `verdicts.py` | a report for each folder; a row for each group: all admitted, none, or two verdicts |
| `score.py` | the score. A pair of class *letter* has one text and whole types that convert: none may differ. A lost file gives `NO SCORE` |
| step | what it does |
|---|---|
