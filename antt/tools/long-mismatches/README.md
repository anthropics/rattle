# long-mismatches

`long_mismatches.py` plants small slips in admitted texts to get long type mismatches, and measures whether AnTT's refusal shows where its two sides differ.
Its docstring lists its commands and options.
It needs Python 3.10 or later, and `tools/paste-back/paste_back.py` beside it, whose reader of texts and whose copies of the tree it uses.

## Why

A refusal's quoted terms can lose their middles just where its two sides differ, or a side "could not be computed".
Authors of hand-written proofs in Rattle's logic met that.
Every design for refusals had been judged on short ones: a planted `refl` gives a refusal of 437 to 496 bytes at the median.
This tool gives long ones, each with what is true of it, so that a new way of wording or cutting can be judged by running the tool on two builds.

## How to run it

```
python3 tools/long-mismatches/long_mismatches.py --antt PROGRAM --whole-antt UNCAPPED --tree . --out OUT --jobs 12 plant
python3 tools/long-mismatches/long_mismatches.py --antt OTHER --whole-antt UNCAPPED --tree . --out OUT2 --jobs 12 again OUT/rows.jsonl
python3 tools/long-mismatches/long_mismatches.py compare OUT/rows.jsonl OUT2/rows.jsonl
```

PROGRAM and OTHER are release builds of AnTT; UNCAPPED is a build whose caps are raised ("The uncapped build", below). OUT must lie outside the tree; a run first deletes `OUT/work`, `OUT/rows.jsonl`, `OUT/table.txt` and `OUT/beside`.
For a consumer's texts, `--tree` is a folder that holds the consumer's project and every library that its project file names, and `--project` is the project's folder below it.
The run prints its tables, and leaves them in `OUT/table.txt` beside `OUT/rows.jsonl`.
The same texts, options and seed give the same first slips: `slips` prints a fingerprint of them, and runs no antt. What `--deep` adds depends on PROGRAM's refusals.
`again` plants the slips of an earlier run's rows, by the edits that the rows hold, so it needs the same texts and no seed. It keeps whole what the earlier run kept, and whatever is long now. Without `--whole-antt` and `--hole` it takes the earlier run's truth: the two whole sides depend on the slip and the text, not on how a build words its message.
`list` makes of a run's rows a list for `again`: the slips, which were kept, the truth, and nothing else of the refusals.
`corpus` takes, of the rows kept whole, one of each kind, place and length in each definition, so that no one definition outweighs the rest: for a quick comparison.
Each row has the `seconds` that its one call of `antt report` took, by the wall clock, and `compare` sets two runs' seconds side by side. They mean something only for two builds that are run alike, on a box that is as busy for the one as for the other: `again --antt PROGRAM --beside OTHER` has each worker give each slip to both programs before it takes the next slip; the slip's name says which goes first. OTHER's rows are left in `OUT/beside/rows.jsonl`. `compare` then also tells the mean of what a slip takes more in the second run, with its standard error. A control, a build beside a byte copy of itself on 4,875 slips at 32 jobs: the copy took 0.0020 s more a slip (standard error 0.0018 s), where the median slip takes 0.54 s; no outcome, length, class or line of `antt check` differed.
`measure` reads a run's rows and measures them anew, with no antt: a row holds the whole error as `antt report` gives it, `antt check`'s lines for it, and the truth.

## The slips

Each slip is one small change by tokens, planted ALONE in its file: what depends on a refused declaration is skipped, so two slips would hide one another.
A row has what stood there (`was`), what stands there now (`now`), the edits, the place, and whether it stands in a definition's statement or in its proof.

| kind | what is changed |
|---|---|
| `swap` | two arguments of a call change places: two whose types the head's signature writes alike (`like_typed`), failing that two neighbors |
| `variable` | a variable of the clause's left-hand side gives way to another of them |
| `sibling` | a name gives way to another that is in scope in the file, whose signature has as many explicit arguments and the same first word in its result; those spelled most alike first |
| `numeral` | n becomes n + 1 or n - 1 |
| `constructor` | another constructor of the same data type with as many fields |
| `field` | `.0` becomes `.1`, or a field's name another field of the same record |
| `step-dropped`, `step-doubled` | a member of a chain by `$`, `∙` or `∘` goes, or stands twice |
| `argument-dropped`, `argument-doubled` | an explicit argument of a call goes, or stands twice: what a caller meets when a signature has gained or lost an argument |
| `signature-gains` | a definition's signature really gains an argument, a copy of one of its own argument types, each of its clauses gets a `_` for it, and the refusals are those of its users in the same file |
| `unfolding-dropped` | a definition's `unfolding` line goes, or one name of it |
| `refl` | a clause's right-hand side becomes `refl`: the control, since earlier measures of refusals used this slip alone |

The texts are read by layout and brackets, not by AnTT's parser, and a word is taken for an operator if some mixfix name of the tree that begins or ends with `_` has it between its underscores.
A slip that is no slip shows as a text that AnTT admits, or that stops the file, and is counted so.
First `--per-kind` slips of each kind are planted in each definition's statement and in its proof. In a definition that gave a long refusal more are planted, up to `--deep` of each kind.

## What is kept

The row's error is the first error of the first declaration that AnTT refuses, which is what an author reads first.
Every slip has a row with the error's kind and lengths.
A refusal that tells two sides (its error has `expected` and `actual`, or its sentence is "`L` ≟ `R`: does not hold") is kept WHOLE if a side has over 1,224 bytes, past which AnTT takes a middle out; of the shorter ones one in `--one-in` is kept, by the hash of the slip's name.

## The truth

AnTT's own prints cannot say what they leave out. Two things can.

**The uncapped build** (`--whole-antt`): the same source with six constants raised, so that a message's terms are printed to 256 KiB and nothing is taken out of them, and one held where it was. It is an instrument, and is never to land. `cargo build --release -p antt` takes nine and a half minutes at 12 jobs.

```
crates/antt-elab/src/report.rs     SHOWN_CAP 4096 -> 1 << 18;  SPAN_CAP 1200 -> 1 << 20;  DIFFERENCE_CAP (160, 60) and SHORTER_PART_CAP (400, 60) -> (1 << 20, 60)
crates/antt-text/src/print.rs      SHOWN_BYTES 4_096 - … -> (1 << 18) - …
crates/antt-text/src/readback.rs   SHOWN_STEPS 65_536 -> 16 << 18
crates/antt-elab/src/elab/seen.rs  one_line_of: `_ => crate::report::PRINT_CAP` -> `_ => 4096 - 1 - antt_text::print::CUT_MARKER.len()`
```

