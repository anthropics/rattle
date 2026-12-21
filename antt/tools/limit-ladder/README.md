# limit-ladder

`limit_ladder.py` runs texts that are right under ladders of small limits, and fails if AnTT calls one of them refused.
Its last line says how many runs there were, how often each kind of limit was met, and which runs were not clean.

## What it is for

Whoever runs AnTT goes by its exit status: 0, all is admitted; 1, something is refused, so the text is at fault; 3, a limit was met, and AnTT could not tell.
"Refused" has to be true at every larger limit.
So a text that AnTT accepts at the default limits must end in 0 or in 3 under any smaller limit, and never in 1.

A known fault broke that: where a limit stopped one declaration, another that needed it could be refused in words that blamed its author.
It was found, and its cure was checked, by sweeps like these.
A unit test holds one road (`crates/antt-elab/src/tests/skipped_for_anothers_sake.rs`).
The ladders reach the roads that nobody has thought of yet.

## When to run it

It is made for the night's runs on trunk, after the night's build with debug assertions.
Run it by hand on a change to what AnTT does at a limit, or to what it tells of a declaration that rests on one that was not admitted.
It is no gate: no landing waits for it.
The gate runs only `--cases`, which takes a few seconds and needs no antt.

## How to run it

```
python3 tools/limit-ladder/limit_ladder.py fixtures --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py choices --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py projects --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py --cases
```

`PROGRAM` is a build of AnTT; take one with debug assertions, since the texts meet AnTT in states that no other run reaches.
Everything is written under `DIR`, which must lie outside the tree.
A run first empties `DIR/control`, `DIR/rattle`, `DIR/choices` and `DIR/out`.
No run takes anything from a cache, and the tree is only read.

| option | meaning |
|---|---|
| `--tree TREE` | the AnTT tree whose texts are swept; default: the one that holds this tool |
| `--jobs N` | how many runs of antt are under way at a time (default: 12 for `fixtures`, 4 for `projects`) |
| `--timeout S` | how many seconds one run may take (default: 120 for `fixtures`, 1500 for `projects`); a run that takes longer is not clean |
| `--process-memory SIZE` | handed to antt, which bounds the whole run by it (default: `6GiB` for `fixtures`, `24GiB` for `projects`) |
| `--only GLOB` | `fixtures`: only the fixtures whose path below `fixtures/surface/accept`, without `.antt`, fits the pattern, as in `'clauses/*'` |
| `--every K` | `fixtures`: only every K-th fixture: a quick sample |
| `--threads J` | `projects`: antt's `-j` (default 6) |
| `--project DIR` | `projects`: one more project, which must be right and stand by itself; once for each |
| `--rattle-logic DIR` | `projects`: the folder that holds the `antt-project.json` of Rattle's logic; default: what `ANTT_RATTLE_LOGIC` names; with neither, it is not swept |

With the defaults, all the runs of `projects` together may take `--jobs` times `--process-memory`, 96 GiB, and use `--jobs` times `--threads` threads.

## What `fixtures` runs

Every accept fixture of the surface language (`fixtures/surface/accept`), where it lies, with the flags of its `-- flags:` line, by `antt report`.

1. At the default limits. It must end in 0.
2. Under `--step-limit N`, for each rung `N` of a ladder that is read off that first report.
   For what the dearest task of each declaration took, in elaboration and in the kernel: one step less, and each eighth of it.
   These are the limits that stop one declaration and spare those that need it.
   And from the dearest task of all downward, each rung nine tenths of the last, down to 16.
   These are the limits that stop a task half-way.
   And above the dearest task: twice its steps, 15,000, 105,000 and 900,000.
   These find a tactic that leaves out or shortens a try because few steps are left.
3. Under five values of `--memory-limit`, from 1 to 16 MiB. Few fixtures meet these, so this ladder need not bite.

The errors are read from the report: the file's own (`declarations`), those of the modules that it imports (`declaration_reports` of each entry of `modules`), and what stopped either.

## What `choices` runs

Texts that the script makes: `first_of` over a tactic whose work comes near a bound of its own, and another way behind it that gives another term; and the same dear work in a list's entry, a case, a `where` function, a look-up and a goal.
Each is run as a fixture is, under fixed ladders of steps and memory. A limit may stop such a text; it may not choose its term.

## What `projects` runs

