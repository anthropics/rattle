# match-faults

`run.py` plants faults in a copy of AnTT's compiler of matches, runs small made-up texts under them, and scores which guard sees each fault.
The compiler of matches is the crate `antt-matches` and the part of `antt-refiner` that calls it (`src/matches/`).
The kernel types the term that the compiler makes, so a fault there cannot prove anything false.
But a well-typed term can still compute something else than the written clauses say, and the kernel does not know the clauses.
The check of clauses holds the term to the text; this tool measures what it catches, and a change that blinds it turns the run red.
It is made to run by night; the gate (`./devloop.sh`) should run only `--self-test`, which takes under a second.

## How to run it

```
python3 tools/match-faults/run.py --tree TREE --work DIR --jobs 10
python3 tools/match-faults/run.py --self-test
```

`TREE` is an AnTT tree, which is only read.
Everything is written under `DIR`, which must lie outside `TREE`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out` and `DIR/target`.
The build is `--offline`: it fetches nothing, so the machine must have built AnTT at this `Cargo.lock` before, or the run ends `COULD NOT RUN`.
The build and every run of AnTT are at `nice 19`, and `--jobs` bounds both.

1. It copies `Cargo.toml`, `Cargo.lock`, `crates/`, `kernels/` and `tools/` to `DIR/tree`.
2. It makes every edit of `faults.py` in the copy, all at once.
   Each fault sleeps until the environment variable `ANTT_MATCH_FAULTS` names it, so one build serves every run.
   No file of `TREE` changes, and AnTT itself has no such switch.
3. It builds the copy (`cargo build -p antt`, the dev profile) and keeps the program as `DIR/antt-with-faults`.
4. It writes each text of `texts/` to a folder under `DIR/texts`, with `texts/PRELUDE` in front, and runs `antt report --no-cache` on it.
   Each text runs with no fault on, and with each set of faults that its header names, once for each guard.
5. It holds what it found against `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` and `DIR/target`, and prints one last line.

`--target-dir DIR2` builds there, and leaves that folder alone afterward.
`--keep-build` removes nothing.
`--antt PROGRAM` skips steps 1 to 3 and runs a program that an earlier run kept.

## The guards

A column of the table for each; `COLUMNS` at the head of `run.py` has the variables that set them.

| column | what holds the term to the text |
|---|---|
| `nobody` | nothing: the kernel's typing of the term alone (an edit of `faults.py` turns the check off under `ANTT_MATCH_NOBODY`) |
| `check` | AnTT as it is: each clause and case is read again from its text, and the kernel is asked whether it holds by computation |

When a guard goes or a new one comes, change `COLUMNS`, and the table's columns with it.

## The texts

A text is a file `texts/SHORT-what-it-is.antt`; the table names it by `SHORT`.
Its header has three lists.
`-- FAULTS:` the sets of faults that it is run under; a set of several is written with commas (`m1,m3`).
`-- WATCH:` the functions that the faults are aimed at.
`-- TRUE:` lemmas by `refl`, on closed values, that are true of those functions AS WRITTEN and false of what the fault makes of them.
