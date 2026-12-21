# statement-faults

`run.py` plants faults in a copy of AnTT's elaborator, runs small made-up texts under them, and scores who sees each fault.
It is for a known fault: the kernel judges the elaborator's terms, and no trusted code holds those terms to the text.
"No fault of that kind is known" says little by itself.
This tool measures instead what would happen if there were one: which check refuses the text, or whether none does.
It is made to run by night; the gate (`./devloop.sh`) runs only `--self-test`, which takes under a second.

## How to run it

```
python3 tools/statement-faults/run.py --tree TREE --work DIR --jobs 12
python3 tools/statement-faults/run.py --self-test
```

`TREE` is an AnTT tree, which is only read.
Everything is written under `DIR`, which must lie outside `TREE`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out`, `DIR/target` and `DIR/antt-with-faults`.
A whole run takes two to five minutes with 12 jobs on a shared machine, nearly all of it the build.
It takes about 1.2 GB of disk while it builds, of which about 80 MB stay.
The build is `--offline`: it fetches nothing, so the machine must have built AnTT at this `Cargo.lock` before, or the run ends `COULD NOT RUN`.

1. It copies `Cargo.toml`, `Cargo.lock`, `crates/`, `kernels/` and `tools/` to `DIR/tree`.
2. It plants every fault of `faults.py` in the copy, all at once.
   Each sleeps until the environment variable `ANTT_STATEMENT_FAULTS` names it, so one build serves every run.
   No file of `TREE` changes, and AnTT itself has no such switch.
3. It builds the copy (`cargo build -p antt`, the dev profile, so debug assertions are on) and keeps the program as `DIR/antt-with-faults`.
4. It writes each text of `texts/` to `DIR/texts`, with `texts/PRELUDE` in front, and runs `antt report --no-cache` on it for each row of `expected.tsv`.
   Each run has 120 seconds and 30 GB of address space.
5. It holds what it found against `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` and `DIR/target`, and prints one last line.

`--target-dir DIR2` builds there, and leaves that folder alone afterward.
`--keep-build` removes nothing.
`--antt PROGRAM` skips steps 1 to 3 and runs a program that an earlier run kept.

## The last line and the exit status

| word | exit | meaning |
|---|---|---|
| `GREEN` | 0 | every row came out as the table has it |
| `RED` | 1 | some row differs from the table, or the table is not whole (a text without a row, a floor not met) |
| `LOUD` | 2 | a statement that is marked false was admitted in some run: AnTT's kernel holds a proof of `Empty` or of 0 = 1 |
| `COULD NOT RUN` | 3 | a fault could not be planted, the build failed, the table cannot be read, the control did not bite, or this script failed |

`LOUD` wins over the others, then `COULD NOT RUN`.
The line is the last of standard output, and `DIR/out/line.txt` holds it too:

```
STATEMENT-FAULTS GREEN: planted M of M (not planted: none); texts T; runs R; seen while elaborating a, by the kernel's question b, at admission c, by nobody d (NAMES), without effect e; against the table: the same s, NOW SEEN BY NOBODY k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); admitted what is false: n (NAMES), control bites
```

A row's name is `SET@TEXT`, as in `e2,e3@PAIRc`; a list with nothing in it reads `none`.
The counts a to e are over the rows with a switch on.
`runs` counts every run of AnTT.
With `--antt` the run plants nothing, and the line says `planted 0 of M (not planted: all:--antt-gave-the-program)`.
A run that stops before it plants says `planted 0 of M (not planted: all:the-run-stopped-before-planting)`.
After `COULD NOT RUN` the line ends in `; why: …`.

**The control.**
A program without the switches would show every fault as without effect.
So the table's head names one row whose fault must be seen (`# control SET TEXT WHO`), and every text must end as the table has it with no switch on.
The line then says `control bites`; otherwise `CONTROL DID NOT BITE`, and the run counts for nothing.

## How it tells who saw a fault

Dropped text is text that the elaborator reads and checks and then leaves out of the term.
A text is stated when the elaborator puts it to the kernel as a closed question.

A declaration passes three guards.

| class in the table | who refuses |
|---|---|
| `elaborator` | the elaborator's own code, while it elaborates |
| `question` | the kernel's own task, asked a closed statement that the elaborator wrote: that a dropped text is typed, that a written clause holds, that what an `elim` compiles to is typed |
| `admission` | the kernel's own task, when it types the finished item |
