






























   Each run has 120 seconds and 30 GB of address space.
   Each sleeps until the environment variable `ANTT_STATEMENT_FAULTS` names it, so one build serves every run.
   Either the bad text itself got through, or a statement that is false as written did, because the definition that it speaks of was misread and let through.
   If a definition that both runs admit has other kernel hashes (the report's `kernel` field), it was misread and nothing said so: `nobody`, and the fifth cell says `NAME:other-term`.
   No file of `TREE` changes, and AnTT itself has no such switch.
   Otherwise `as-control`: the fault is without effect on this text.
  A declaration that is `rejected` with no error of its own is a member of a `mutual` block that another member's error refuses (`with-its-block`).
  A refused declaration with no such line is `elaborator`; so is one that an assertion of AnTT's stops.
  A refused declaration's first line decides: `question`, or else `admission`.
  Each line gives a byte offset in the text, and the report gives each declaration's (`span.bytes`), so a line belongs to a declaration.
  Find the change to AnTT that did it; this is what the tool is for.
  If a row of the set `-` moved for an honest reason, bring the table up to date in a change that says why.
  If that was the aim of a change, bring the table up to date in that change or the next.
  It writes a line to standard error when the kernel does not say yes to a question or an item.
  Read the row, and bring the table up to date if the new state is as good.
  The planted faults are in the elaborator alone, so the kernel has admitted something false that it was handed.
"No fault of that kind is known" says little by itself.
"Seen by nobody" means by nothing in that run of AnTT.
# statement-faults
## Adding a fault or a text
## How it tells who saw a fault
## How to run it
## Reading a RED or a LOUD
## The last line and the exit status
## The table
## When a fault no longer fits
**The control.**
- **A declaration's `status` and the `verdict`** in the JSON of `antt report`.
- **A tracer**, which the tool plants beside the faults (`TRACERS` in `faults.py`).
- `CONTROL DID NOT BITE`: read the lines that begin `THE CONTROL:`.
- `LOUD`: report it at once, with the row's name.
- `newly seen`: a guard now sees what none saw.
- `NOW SEEN BY NOBODY`: a guard that saw this fault no longer does.
- `otherwise different`: another guard sees it, a verdict moved, or a fault that was without effect on a text is now seen by nobody there.
1. A declaration that was not admitted is admitted now: `nobody`.
1. It copies `Cargo.toml`, `Cargo.lock`, `crates/`, `kernels/` and `tools/` to `DIR/tree`.
2. It plants every fault of `faults.py` in the copy, all at once.
2. Otherwise, the first declaration in the file that ended otherwise than before: the class is who refused it.
3. It builds the copy (`cargo build -p antt`, the dev profile, so debug assertions are on) and keeps the program as `DIR/antt-with-faults`.
3. No declaration ended otherwise, and the verdict is the same.
4. It writes each text of `texts/` to `DIR/texts`, with `texts/PRELUDE` in front, and runs `antt report --no-cache` on it for each row of `expected.tsv`.
5. It holds what it found against `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` and `DIR/target`, and prints one last line.
`--antt PROGRAM` skips steps 1 to 3 and runs a program that an earlier run kept.
`--keep-build` removes nothing.
`--self-test` does not compile the planted copy: only a whole run shows that it still builds.
`--target-dir DIR2` builds there, and leaves that folder alone afterward.
```
```
```
```
`DIR/out/expected.proposed.tsv` holds the rows as the last run found them, to copy from.
`DIR/out/reports/SET@TEXT.json` is AnTT's whole report of that run.
`DIR/out/rows.tsv` has a line for each row: what was found, and in the last cell `the same` or `THE TABLE HAS: …`.
`expected.tsv` has six cells a row, with tabs between them: the set of faults (`-` for none), the text's short name, the report's verdict, the class, what changed against the run with no switch (`NAME:before>after`), and how each false statement ended.
`LOUD` wins over the others, then `COULD NOT RUN`.
`run.py` plants faults in a copy of AnTT's elaborator, runs small made-up texts under them, and scores who sees each fault.
`runs` counts every run of AnTT.
`TREE` is an AnTT tree, which is only read.
A declaration passes three guards.
A fault: add an entry to `FAULTS` (a short name, what it is, its edits, each behind `antt_values::planted("NAME")`), a row `NAME * = as-control - =`, and a row for each text on which it should bite.
A program without the switches would show every fault as without effect.
A row whose text is `*` stands for every text that the set has no row for.
A row's class comes from how each declaration of the text ended, held against the run with no switch on.
A row's name is `SET@TEXT`, as in `e2,e3@PAIRc`; a list with nothing in it reads `none`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out`, `DIR/target` and `DIR/antt-with-faults`.
A run that stops before it plants says `planted 0 of M (not planted: all:the-run-stopped-before-planting)`.
A text is stated when the elaborator puts it to the kernel as a closed question.
A text: add `texts/SHORT-words.antt`, without the prelude.
A whole run takes two to five minutes with 12 jobs on a shared machine, nearly all of it the build.
After `COULD NOT RUN` the line ends in `; why: …`.
An `as-control` row writes `=` for the verdict and for the false statements: both are the control's.
An edit of `faults.py` names a file, the text that stands there and the text that is put for it.
Dropped text is text that the elaborator reads and checks and then leaves out of the term.
Each false statement needs a row in which it reaches the kernel's admission, or its being refused shows nothing about the kernel.
Everything is written under `DIR`, which must lie outside `TREE`.
For rule 2, a declaration that is refused both times, by different guards, counts only if the text's `-- WATCH:` line names it.
If the code that the fault weakened is gone, remove the fault and its rows, lower the floor, and say so in the change's description.
If your change reworded such a line, moved it to another file, or wrote its text a second time there, `--self-test` fails in your gate with `NOT PLANTED: NAME: …`.
In a row of the set `-` the fourth cell says how the `-- WATCH:` definitions ended: `admitted`, or who refused the first that was not.
It is for a known fault: the kernel judges the elaborator's terms, and no trusted code holds those terms to the text.
It is made to run by night; the gate (`./devloop.sh`) runs only `--self-test`, which takes under a second.
It takes about 1.2 GB of disk while it builds, of which about 80 MB stay.
Its header says what it tries, names the definition in which a fault is to land (`-- WATCH: NAME`), and lists the closed statements that are false whatever the elaborator does (`-- FALSE: NAME …`: `Empty`, 0 = 1).
No message's words are read, since messages are reworded often, and the report's error kinds do not tell the three apart.
Open `faults.py` at that name, and bring the old text and the new text up to date so that the fault still does what its description says.
python3 tools/statement-faults/run.py --self-test
python3 tools/statement-faults/run.py --tree TREE --work DIR --jobs 12
Raise the floors.
So the table's head names one row whose fault must be seen (`# control SET TEXT WHO`), and every text must end as the table has it with no switch on.
STATEMENT-FAULTS GREEN: planted M of M (not planted: none); texts T; runs R; seen while elaborating a, by the kernel's question b, at admission c, by nobody d (NAMES), without effect e; against the table: the same s, NOW SEEN BY NOBODY k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); admitted what is false: n (NAMES), control bites
Tests in the gate may still catch such a fault in the code.
That line names the definition in which the fault is to land.
The build is `--offline`: it fetches nothing, so the machine must have built AnTT at this `Cargo.lock` before, or the run ends `COULD NOT RUN`.
The counts a to e are over the rows with a switch on.
The last line counts the first as "seen while elaborating".
The line is the last of standard output, and `DIR/out/line.txt` holds it too:
The line then says `control bites`; otherwise `CONTROL DID NOT BITE`, and the run counts for nothing.
The old text must stand in the file exactly once.
The table changes only in a change request that says why.
The table's head holds the floors (`# floor faults N`, and so for `texts` and `rows`): a run over fewer is RED, so a tool that ran over nothing is not green.
These marks are read:
This tool measures instead what would happen if there were one: which check refuses the text, or whether none does.
To run one row by hand: `cd DIR/texts && ANTT_STATEMENT_FAULTS=e2,e3 ../antt-with-faults check --no-cache PAIRc-misleading-pair-by-a-clause.antt`.
Two more classes can stand in the fourth cell: `stopped`, the file was not read to its end (it does not parse, for one), and `broke`, there was no report, or the rules above do not cover how the run ended.
Why the exception: the elaborator leaves the last comparison of a plain definition's body to the kernel's admission where it can, and some switches turn that off, so a statement such as `reads-false` moves from `admission` to `elaborator` and nothing has been seen.
With `--antt` the run plants nothing, and the line says `planted 0 of M (not planted: all:--antt-gave-the-program)`.
Write `?` in the cells that you do not know, make a whole run, and copy the rows from `DIR/out/expected.proposed.tsv` once you have read them.
| `admission` | the kernel's own task, when it types the finished item |
| `COULD NOT RUN` | 3 | a fault could not be planted, the build failed, the table cannot be read, the control did not bite, or this script failed |
| `elaborator` | the elaborator's own code, while it elaborates |
| `GREEN` | 0 | every row came out as the table has it |
| `LOUD` | 2 | a statement that is marked false was admitted in some run: AnTT's kernel holds a proof of `Empty` or of 0 = 1 |
| `question` | the kernel's own task, asked a closed statement that the elaborator wrote: that a dropped text is typed, that a written clause holds, that what an `elim` compiles to is typed |
| `RED` | 1 | some row differs from the table, or the table is not whole (a text without a row, a floor not met) |
| class in the table | who refuses |
| word | exit | meaning |
|---|---|
|---|---|---|
