# match-laws: the two laws of the compiler of matches, tried on generated texts

The specification (`docs/elaborator/matches/`, section 1) states two laws.
These programs write texts that ask them, run AnTT over the texts, and score the reports.

- **Law 1, conversion.**
  One declaration at types that convert gets one verdict, and the emitted terms convert.
- **Law 2, substitution.**
  A text that is admitted under variables bound outside the declaration is admitted at every instance of them, and its term is the instance of the first term.

## To run

    bash tools/match-laws/run.sh BIN WORK [YARD]

`BIN` is a build with debug assertions.
`WORK` is a new or empty folder outside the tree; it takes about 9 GB.
The run takes some five minutes at 12 processes (`JOBS` for Law 1, `RJ` for Law 2), and its last line begins `MATCH-LAWS GREEN` or `RED`.
No gate runs it: run it for a change to the compiler of matches, or to what conversion decides.

`YARD` holds more sets for Law 1, a folder each, whose generators were not kept.
Without it Law 1 is asked of the one set that `law1/gen7.py` writes.
`YARD/known-empty.txt` names the folders that AnTT refuses whole.

## Law 1 (`law1/`)

A *group* is one declaration at several spellings of a type, named `gNAME-spelling` in one file.
`score.sh` runs the steps in order:
