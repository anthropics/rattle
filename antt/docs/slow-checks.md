# When an AnTT check is slow, or stops at a limit

For whoever writes AnTT proofs, in the minute a check comes back slow or refused.
Read this page, then the one entry under `slow-checks/` to which its questions send you.
It goes on from `primer.md` §6.2.
The looks want the program `antt`, which a Rattle kit does not have: there, go by the refusal's words and the questions.
A figure beside a toy's name was run on that toy.
So were the figures of AnTT's ports, by hand and once.
Paths are from `docs/`: the toy `E1Fun` is `slow-checks/toys/src/E1Fun.antt` ([how to run them](slow-checks/toys/README.md)).
**Costs move within days here.
Measure again on the tip before you engineer anything.**

## When to stop

This page is for a declaration at or near a limit, or a check that takes minutes.
In AnTT's libraries and its three ports nothing is refused, and no task comes near the limit.
If the cost grows in proportion to the text or the run, raise the limit and go on.
If it doubles with each step of size, ten times the limit buys three steps: find the cause.
Files that say "Do not edit by hand" are generated: mend the generator, not the file.

## Words

- *E* is elaboration steps: your text is turned into a term.
  *K* is kernel steps: that term is checked.
  Do not add them.
- A *task* is one declaration's elaboration with its `where` helpers, the check of its written clauses, one call of a tactic, one kernel item's check, or one normal form.
  Limits are held against each task, so a sum can pass them.
- The *phases* of E: `signature`, `terms` (what you wrote, and tactics' work), `unification` (comparisons), `zonking` (solutions are put in place), `clauses` (a match is compiled), `confirmation` (it is held against your clauses).
- An *unknown*, or *blank*, is an implicit argument, a level or a `_` that AnTT has to fill in.
- A definition *unfolds* where it is an `abbrev` or the proof's `unfolding` line reaches it (primer §4.11).
  A call of any other stays shut, and is compared by its arguments.
  A call that has not been opened yet is *folded*.
- Steps are the same on every machine and in every run, unless the machine stopped a declaration (`out-of-memory`, `out-of-stack`): its steps say how far that run got.

## Which limit?

| AnTT says | the limit | what moves it |
|---|---|---|
| "stopped at the step limit" | 50,000,000 steps a task | `--step-limit N` |
| "past 512 MiB new values count as steps" | the same: the kernel's check counts some 14,000 steps for each further MiB | `--step-limit N`; entry [4](slow-checks/4-long-run.md) |
| "one operation alone was charged more than the N left" | the same | perhaps nothing: below |
| "stopped after copying or re-reading N parts of very large terms" | 32 for each step of the limit; the report's `steps.toil` | `--step-limit N` |
| "the task's values outgrew the memory limit" | 8 GiB a task | `--memory-limit SIZE`; entries [4](slow-checks/4-long-run.md) and [7](slow-checks/7-function.md) |
| "`simp` broke off", or `rw`, `search` … (`TacticRefused`) | 10,000,000 steps a call (`hlevel` and `assumption` have no count), or what it computes nests too deep | `steps n` at the call's end, no flag: entry [9](slow-checks/9-tactics.md) |
| "deep recursion: checking this needs more than the 1024 MiB of stack" | the stack | no flag: entry [7](slow-checks/7-function.md), or cut the run |
| "antt: out of room: this process holds …" | nine tenths of the machine, for the whole run | `--process-memory SIZE`; fewer jobs (`-j`); a `--memory-limit SIZE` under a quarter of it names a declaration that takes the memory, after it has checked the imports again |
| "the session's term arena is full" | 536,870,912 term nodes | `--arena-nodes N`, at most 1,073,741,823 |
| "built and dropped as many temporary terms as the checker can number" | three billion for each thread of a check | no flag: more jobs, or check in batches |

`antt help` defines each flag.

**Read a refusal whole.**
"99% went to comparisons (unification)" tells little.
What follows shows the two types that were being compared; if a blank `?N` stands in them, write it first.

The first words "in the check of `NAME`" or "in the kernel's check of it" mean that K met it; after the second, the figures are those of a second elaboration.
So do the later words "what met the limit is" a question put to the kernel, or the kernel's check of the finished term.

## One charge too large

Such a task had over half of its steps left, and one operation asked for more than all of them at once.
The kernel charges some work by its size, such as a native operation (`--allow-native-ext`) on very large numbers.
A higher `--step-limit` helps only if it covers the charge.
A power whose size may pass 2³⁰ bits is refused under every limit: `2 ^ 2000000000` is refused at 50,000,000 steps and at a thousand times that.
Compute with smaller numbers, or state the fact without computing it.
If half of the steps were spent before such a charge, the refusal has the plain words of the step limit.

