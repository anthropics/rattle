# Benchmarks

All figures here are preliminary.
But for the table under `cross/`, the figures on this page were taken at different states of the old kernel, most of them early ones, and on different machines: run again before you quote one.

Programs for measuring the evaluator, kept beside the fixtures so that numbers quoted in commit
messages can be reproduced. The gate does not time them. A program here that is
built to be enormous (tens of millions of kernel steps: `negpath` from `t131k`, the larger
`cross/` cases) is run with `--step-limit` given, since some pass the checker's default of fifty million per
task; `cross/run.sh` does that through `ANTT_FLAGS`, and
`antt check --timings` prints each item's step count beside its time. All but the texts under `surface/` and
`natural/` are written in the core text format, hence `.core.antt` (plain `.antt` is the surface
language; each of those two folders has its own project file). `workload/` is the
multi-definition workload — a small hand-written cubical library and a dependency-graph
generator — that the parallelism and incrementality measurements are taken on
(`workload/README.md`). `cross/` runs András Kovács's smalltt benchmarks and cctt's negPath on
AnTT and on smalltt, Agda, Lean 4 and cctt side by side (`cross/README.md`).

- `nat-rec.core.antt` — unary naturals: `double` by the plain eliminator (`doubleE`) and by `rec`
  over `Below` (course-of-values recursion, as an elaborator would compile it), `fib` by `rec`.
  `n64k`/`n64kR` compute 65,536 each way; `fib20` is 6,765.

How to run (release build; `nf` includes printing the numeral, the same work for both):

```
cargo build --release -p antt
/usr/bin/time -f "%es %MKB" target/release/antt nf bench/nat-rec.core.antt n64k  > /dev/null
/usr/bin/time -f "%es %MKB" target/release/antt nf bench/nat-rec.core.antt n64kR > /dev/null
```

Measured idle, three runs each: plain eliminator 0.11–0.13 s,
86 MB; `rec` over `Below` 0.31–0.38 s, 142 MB — about 2.7× the time and 1.6× the memory, both
linear in n (hypotheses are passed lazily, so `Below`'s tuple of all smaller results costs a
constant factor, not a change of complexity). `fib20` through `rec`: 0.01 s.

Where that memory goes (`measure.sh`, peak RSS, which does not move with load):
it is mostly the checker thread's *stack*, not the heap — the 1 GiB stack is committed page by
page as it is touched, and `%M` counts those pages. For `n64kR` the evaluator recurses ≈15
frames deep per `Below` level through the outermost `double`, 32,768 levels; its peak grew
from the 142 MB above to 327 MB as the cubical stages' Kan rules added their locals to the
frames of `eval`, `inst`, `force_thunk` and `elim_apply` (the compiler sizes a frame for the
largest match arm, so every program paid for them), and fell to 246 MB when those arms were
moved out of line (`eval.rs`, the note on `Ev::eval`), with CPU time about 15 % lower in
interleaved runs (0.31 → 0.25 s user, six pairs on a shared machine — fewer stack pages touched
are fewer pages faulted in). For `n64k` the deep recursion is not evaluation but reading the 65,536-deep
numeral back (`quote_in`), whose frame the same treatment did not shrink, so its peak, 74–75 MB,
is unchanged by it. The depth itself — recursion linear in the value — is what remains, and is
the value-representation work's to address, not this file's.

- `surface/nat-rec.antt` — the same benchmark in the surface language:
  `Below`'s fields as the `.0`/`.1` of ×, `below`/`double`/`fib` by `elim`, `add` by
  clauses — which the clause compiler lowers with the second argument generalized into the motive
  (`elaborator/matches/` §5.1: one β-redex per recursive step) — and `addE` by `elim m` with n free, the core
  file's hand-written shape; `fibE`/`fib20E` and `plus256kE` are `fib`/`fib20`/`plus256k` over `addE`
  (22 declarations against the core file's 16: the six extra are these variants and `n128k`). The
  normal forms of `fib20`, `n64k`, `n64kR`, `n1k`, `twenty` are byte-identical to the core file's, and
  `fib20E`'s to `fib20`'s, `plus256kE`'s to `plus256k`'s — which shows the values agree; that the
  lowered programs do the same WORK shows in kernel steps (`antt nf --step-limit N`, the least N that
  succeeds): `nf fib20E` 43,414 steps against the core's `fib20` 43,403, `n1k` 5,200 against 5,189,
  `n64k` 327,879 against 327,868 — the +11 each time is the one `add ten …` by clauses inside.
  `surface/add-steps.antt` states the generalization's cost as a conversion: `antt report bench/surface/add-steps.antt`
  makes the kernel decide `add n n ≡ doubleE n` by `refl` at n = 1024 and 2048 with each `add`.

  Measured
  (shared, under load; release build;
  every command a fresh process pinned to one core with `taskset`, items
  rotated within each of 5 rounds, 10–100 runs per item per round; minimum (median) per process,
  process start included; a difference between two such minima is good to ≈0.3 ms near 10 ms
  and only to ≈3 ms at 50–130 ms, as the identical computations below show). *Elaboration against the core-text load.* An empty core file —
  process start — 2.94 (2.95) ms; `check nat-rec.core.antt` 3.41 (3.44) ms, so reading and
  admitting its 16 items costs ≈0.5 ms; an empty surface file 3.66 (3.75) ms — the built-in
  prelude's elaboration is ≈0.7 ms of every surface run; `check nat-rec.antt` 5.21 (5.28) ms, so
  elaborating and admitting its 22 declarations is ≈1.55 ms (5.09 ms, ≈1.4 ms, for the 20 without
  `fibE`/`fib20E`): per item ≈0.07 ms against ≈0.03 ms for the core text — between two and three
  times, a millisecond more for the file. *Evaluation.* `nf n64k` 56.7 (57.4) ms core against 55.6
  (56.6) surface, `nf n64kR` 131 (134) against 130 (134), peak memory 97/97 MB and 162/161 MB: the
  same within the noise (the surface runs even read lower while carrying 1.8 ms more elaboration —
  the ≈3 ms floor at this scale), as the step counts, equal but for the +11, say they must be. *The generalization's run-time cost (D15).* In steps, exact:
  `nf fib20` takes 61,482 steps over clause-defined `add` against 43,414 over `addE` — 18,068 more,
  +42 %. Per recursive `add` call that is ≈2.7 steps here (fib 20 by course of values makes
  Σ_{k≤18} fib k = 6,764 of them, under `rec`'s methods), against exactly one where `add K zero`
  stands at top level (+1,033 steps at K = 1024, +2,059 at 2048) and ≈0.9 as the conversion of
  `add-steps.antt` counts it (14,536 / 28,907 steps against 13,625 / 26,987: +911, +1,920, ≈+7 %) —
  what the extra β-redex costs depends on how its result is consumed. In time:
  `nf fib20` 12.6 (12.8) ms per process over `add`, 10.9 (11.1) over `addE`, 9.4 (9.6) for the core
  file; less each file's own `check` time that is ≈7.4 / 5.7 / 6.0 ms of evaluation, read-back and
  printing, so the generalization costs this computation ≈1.7 ms, roughly +30 % and ≈95 ns per
  extra step — with the ±0.3 ms caveat above (the 5.7 against 6.0 is the same work). `nf plus256k`
  271 (277) ms against `plus256kE` 259 (263): +12 ms on 131,072 extra steps — consistent with that
  rate but within this scale's noise — under 5 % of a run dominated by reading back the
  262,144-deep numeral (peak 353 MB either way).

- `measure.sh BIN [RUNS]` — it stops at the row of accept fixtures today, since some of them want `--allow-axioms`;
  it is meant to give the whole set in one table (both `nat-rec` variants, `memo-shared`,
  every accept fixture, every `workload/` file, plus any `EXTRA` files): wall time with its
  range, CPU time, the summed per-item admission time `antt check --timings` reports (wall-clock
  as well, only without process start-up, parsing and printing) and peak memory. On a shared
  machine every time column moves with load; only peak memory does not, so compare two binaries
  measured back to back and quote ranges. `PERF=1` adds the top twenty symbols of a `perf record` of `n64kR` and
  `memo-shared`. Hardware counters are not available, so there is no
  instruction count. `wide-data.py N` prints an N-constructor data type (the shape of a
  generated opcode table), for admission cost against constructor count.
