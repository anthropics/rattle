

























   A fault is of interest only if the kernel ADMITS the function that it makes.
   Each fault sleeps until the environment variable `ANTT_MATCH_FAULTS` names it, so one build serves every run.
   Each text runs with no fault on, and with each set of faults that its header names, once for each guard.
   No file of `TREE` changes, and AnTT itself has no such switch.
# match-faults
## How to add a fault
## How to run it
## The cells
## The guards
## The last line and the exit status
## The texts
## What the table says
**The built-in prelude goes through the compiler of matches too.** A fault that breaks it fails every text; narrow the fault (as `m3` and `m9` are).
**The control.**
**When an old text no longer fits** the run ends `COULD NOT RUN`, and so does the self-test, naming the file and the edit's first line.
1. It copies `Cargo.toml`, `Cargo.lock`, `crates/`, `kernels/` and `tools/` to `DIR/tree`.
1. The check states a clause's left side from the text and reads the body again in the clause's own variables. So it sees the faults that are planted in the crate, and those in how a leaf binds names, serves calls and applies `where` functions.
1. Write the edit in `faults.py`'s `EDITS`: the old text must stand in its file exactly once, and the new text must behave as the old unless `crate::planted("NAME")` (in `antt-refiner`: `antt_matches::planted("NAME")`) says yes.
2. A tactic's call is made once, and the check takes its term from the leaf. So it does not see `g2` in a call's text (`T9`).
2. Give it a line in `FAULTS`: its name, whether the compiled function is wrong under it, what it is, where.
2. It makes every edit of `faults.py` in the copy, all at once.
3. It builds the copy (`cargo build -p antt`, the dev profile) and keeps the program as `DIR/antt-with-faults`.
3. Name it in the `FAULTS` line of a text that draws it, or write one. Show that it fires: under `nobody` the cell must be `unseen`.
3. Where it goes by the leaf, a wrong label with a right function (`mL`) is a false alarm.
4. `m5` and `m5a` drop written text from the term, which AnTT's guard for such text sees also with the check off.
4. It writes each text of `texts/` to a folder under `DIR/texts`, with `texts/PRELUDE` in front, and runs `antt report --no-cache` on it.
4. Run the tool, read `DIR/out/found.tsv`, and copy the new rows into `expected.tsv` in a change that says why.
5. It holds what it found against `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` and `DIR/target`, and prints one last line.
`-- FAULTS:` the sets of faults that it is run under; a set of several is written with commas (`m1,m3`).
`-- TRUE:` lemmas by `refl`, on closed values, that are true of those functions AS WRITTEN and false of what the fault makes of them.
`-- WATCH:` the functions that the faults are aimed at.
`--antt PROGRAM` skips steps 1 to 3 and runs a program that an earlier run kept.
`--keep-build` removes nothing.
`--target-dir DIR2` builds there, and leaves that folder alone afterward.
```
```
```
```
`DIR/out/build.log` is the build's.
`DIR/out/found.tsv` holds what the run found, in the shape of `expected.tsv`, so that one night's table can be held to another's.
`run.py` plants faults in a copy of AnTT's compiler of matches, runs small made-up texts under them, and scores which guard sees each fault.
`TREE` is an AnTT tree, which is only read.
A cell's name is `SET@TEXT/COLUMN`, as in `m4@D1/check`; a list with nothing in it reads `none`.
A column of the table for each; `COLUMNS` at the head of `run.py` has the variables that set them.
A program without the switches, or one that does not make the checks, would show every fault as without effect or unseen.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out` and `DIR/target`.
A text is a file `texts/SHORT-what-it-is.antt`; the table names it by `SHORT`.
But a well-typed term can still compute something else than the written clauses say, and the kernel does not know the clauses.
Everything is written under `DIR`, which must lie outside `TREE`.
It is made to run by night; the gate (`./devloop.sh`) should run only `--self-test`, which takes under a second.
Its header has three lists.
MATCH-FAULTS GREEN: planted E of E; texts T; runs R; by column: nobody: seen a, unseen b, without effect c, false alarms d; check: …; against the table: the same s, NOW UNSEEN k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); control bites
python3 tools/match-faults/run.py --self-test
python3 tools/match-faults/run.py --tree TREE --work DIR --jobs 10
So the table's head names one cell that must come out as it says (`# control SET TEXT COLUMN CELL`), and every text must be `right` in every column with no fault on.
The build and every run of AnTT are at `nice 19`, and `--jobs` bounds both.
The build is `--offline`: it fetches nothing, so the machine must have built AnTT at this `Cargo.lock` before, or the run ends `COULD NOT RUN`.
The check of clauses holds the term to the text; this tool measures what it catches, and a change that blinds it turns the run red.
The code has moved: find where the planted step now lies and mend the edit. Do not delete the fault.
The compiler of matches is the crate `antt-matches` and the part of `antt-refiner` that calls it (`src/matches/`).
The kernel types the term that the compiler makes, so a fault there cannot prove anything false.
The line is the last of standard output, and `DIR/out/line.txt` holds it too:
The line then says `control bites`; otherwise the run ends `COULD NOT RUN` and counts for nothing.
Under a fault that leaves the function right (`faults.py` marks them), any refusal is a FALSE ALARM.
When a guard goes or a new one comes, change `COLUMNS`, and the table's columns with it.
| `broke` | no report, a timeout, or a declaration that the header names is missing |
| `check` | AnTT as it is: each clause and case is read again from its text, and the kernel is asked whether it holds by computation |
| `COULD NOT RUN` | 3 | an edit does not fit, the build failed, the table is not whole, the control did not bite, or this script failed |
| `GREEN` | 0 | every cell came out as the table has it |
| `nobody` | nothing: the kernel's typing of the term alone (an edit of `faults.py` turns the check off under `ANTT_MATCH_NOBODY`) |
| `RED` | 1 | some cell differs from the table; or, in the self-test, the tool's own files do not fit each other |
| `right` | everything is admitted: the fault had no effect here, or leaves the function right |
| `unseen` | the watched functions are admitted and a true lemma is refused: a well-typed wrong function is in, and the guard said nothing |
| a kind, `ClauseNotConfirmed`; or a kind and a code, `Internal:match-internal-state-breaks-an-invariant` | the first watched function that is not admitted was refused so: the fault was seen. They are read off the report's data, never off a message's words |
| cell | meaning |
| column | what holds the term to the text |
| word | exit | meaning |
|---|---|
|---|---|
|---|---|---|
