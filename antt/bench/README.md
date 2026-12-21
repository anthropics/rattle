

























  (22 declarations against the core file's 16: the six extra are these variants and `n128k`). The
  (56.6) surface, `nf n64kR` 131 (134) against 130 (134), peak memory 97/97 MB and 162/161 MB: the
  (`elaborator/matches/` §5.1: one β-redex per recursive step) — and `addE` by `elim m` with n free, the core
  (shared, under load; release build;
  +42 %. Per recursive `add` call that is ≈2.7 steps here (fib 20 by course of values makes
  24,993 computed where it was made.
  262,144-deep numeral (peak 353 MB either way).
  271 (277) ms against `plus256kE` 259 (263): +12 ms on 131,072 extra steps — consistent with that
  `add-steps.antt` counts it (14,536 / 28,907 steps against 13,625 / 26,987: +911, +1,920, ≈+7 %) —
  `antt check --no-cache -j 1 --timings bench/heavy-cap.core.antt` prints `t`'s steps: 459,448. The value made once cost 1,366,615 read layer by layer, and
  `asymptotics`) and cctt's negPath, generated per case for AnTT, smalltt, Agda, Lean 4 and cctt and run as fresh processes under `/usr/bin/time` (`cross/README.md` has the method).
  `Below`'s fields as the `.0`/`.1` of ×, `below`/`double`/`fib` by `elim`, `add` by
  `fib20E`'s to `fib20`'s, `plus256kE`'s to `plus256k`'s — which shows the values agree; that the
  `fibE`/`fib20E`): per item ≈0.07 ms against ≈0.03 ms for the core text — between two and three
  `lib/` in a scratch project, states
  `memo-shared`. Hardware counters are not available, so there is no
  `n64k` 327,879 against 327,868 — the +11 each time is the one `add ten …` by clauses inside.
  `n64k`/`n64kR` compute 65,536 each way; `fib20` is 6,765.
  `nf fib20` 12.6 (12.8) ms per process over `add`, 10.9 (11.1) over `addE`, 9.4 (9.6) for the core
  `nf fib20` takes 61,482 steps over clause-defined `add` against 43,414 over `addE` — 18,068 more,
  `surface/add-steps.antt` states the generalization's cost as a conversion: `antt report bench/surface/add-steps.antt`
  `t262k`, `t1m` are n = 2¹⁰, 2¹³, 2¹⁷, 2¹⁸, 2²⁰. The transport is about 107 kernel steps per
  `true`/`false` by parity (`c`, the contractibility half of `not`'s equivalence, is a parameter the
  `turn c n = coe 0 1 (i. cover c (loopN n @ i)) true` eliminates the composite (com in `Type`,
  `winding (int_loop (±N)) ≡ ±N` by `refl` and reports the kernel steps `antt report` counts for
  a composition with twenty tubes whose cap is `even (40 · 40)`. The cap's
  admitting it (the conversion forces the whole computation; `check --timings` does not cover
  admitting its 16 items costs ≈0.5 ms; an empty surface file 3.66 (3.75) ms — the built-in
  and only to ≈3 ms at 50–130 ms, as the identical computations below show). *Elaboration against the core-text load.* An empty core file —
  AnTT decides NatConv and TreeConv by unfolding lazily, in a few hundred kernel steps, so those rows do not measure
  around the circle, by transport in the double cover. `loopN n` is an n-deep nest of composites
  as well, only without process start-up, parsing and printing) and peak memory. On a shared
  AT S¹ (each a value `fhcom`); `cover` is S¹'s eliminator into the universe with `loop ↦ ua not`;
  cctt was last run beside an early kernel, on another machine: 0.65 s at 10⁵ against AnTT's 1.05 s.
  clauses — which the clause compiler lowers with the second argument generalized into the motive
  coerced through N V types of `ua suc_equiv` (`suc_equiv` a genuine equivalence, by `iso_to_equiv`)
  coercion from 1 to 0, which reads the fiber's center (`pred_ℤ`). The script mounts
  composition (`t8k`: 876,804), so `t131k` takes ≈14 M and `t1m` passes the default of fifty million per task:
  conversion, tree forcing), its elaboration benchmarks (`stlc_small`, `stlc_lessimpl`,
  elaborating and admitting its 22 declarations is ≈1.55 ms (5.09 ms, ≈1.4 ms, for the 20 without
  evaluation: ForceTree does. Lean's NatConv time is its elaborator's. AnTT runs every row on one thread.
  every accept fixture, every `workload/` file, plus any `EXTRA` files): wall time with its
  every command a fresh process pinned to one core with `taskset`, items
  extra step — with the ±0.3 ms caveat above (the 5.7 against 6.0 is the same work). `nf plus256k`
  file's hand-written shape; `fibE`/`fib20E` and `plus256kE` are `fib`/`fib20`/`plus256k` over `addE`
  file; less each file's own `check` time that is ≈7.4 / 5.7 / 6.0 ms of evaluation, read-back and
  forward rule never inspects). `turn8`, `turn513`, `turn4096`, `turn32k`, `turn32k1`.
  generated opcode table), for admission cost against constructor count.
  i.e. n formal composite types over n V types) and coerces `true` through all of it, reading back
  instruction count. `wide-data.py N` prints an N-constructor data type (the shape of a
  it is meant to give the whole set in one table (both `nat-rec` variants, `memo-shared`,
  look-through is recorded in that definition's trace). Fifty proofs each force `fib 20` twice
  lowered programs do the same WORK shows in kernel steps (`antt nf --step-limit N`, the least N that
  machine every time column moves with load; only peak memory does not, so compare two binaries
  makes the kernel decide `add n n ≡ doubleE n` by `refl` at n = 1024 and 2048 with each `add`.
  Measured
  measured back to back and quote ranges. `PERF=1` adds the top twenty symbols of a `perf record` of `n64kR` and
  Medians of 5 runs of AnTT and 3 of the others, on eight quiet cores of a Xeon at 2.6 GHz, start-up taken off, with the new kernel and elaborator as built by `tools/pgo/build.sh` (smalltt ea99b0f4 under GHC 9.10.3, Agda 2.8.0, Lean 4.33.1):
  normal forms of `fib20`, `n64k`, `n64kR`, `n1k`, `twenty` are byte-identical to the core file's, and
  over `Below` (course-of-values recursion, as an elaborator would compile it), `fib` by `rec`.
  pairTest at 30 and idTest at 40 take 0.01 s or less. negPath, under the old kernel's `antt nf`, took 3.1 s at 2¹⁷ and overflowed the 1 GiB stack at 2²⁰;
  prelude's elaboration is ≈0.7 ms of every surface run; `check nat-rec.antt` 5.21 (5.28) ms, so
  printing, so the generalization costs this computation ≈1.7 ms, roughly +30 % and ≈95 ns per
  process start included; a difference between two such minima is good to ≈0.3 ms near 10 ms
  process start — 2.94 (2.95) ms; `check nat-rec.core.antt` 3.41 (3.44) ms, so reading and
  range, CPU time, the summed per-item admission time `antt check --timings` reports (wall-clock
  rate but within this scale's noise — under 5 % of a run dominated by reading back the
  real integers: `winding (int_loop (±N))` from `lib/src/Circle/LoopSpace.antt`, an N-deep composite at S¹
  rotated within each of 5 rounds, 10–100 runs per item per round; minimum (median) per process,
  same within the noise (the surface runs even read lower while carrying 1.8 ms more elaboration —
  spliced prelude term) n times each (`docs/kernel/universe.md`). `t1k`, `t8k`, `t131k`,
  stands at top level (+1,033 steps at K = 1024, +2,059 at 2048) and ≈0.9 as the conversion of
  succeeds): `nf fib20E` 43,414 steps against the core's `fib20` 43,403, `n1k` 5,200 against 5,189,
  surface files yet), then times `antt nf` of each numeral and checks the answer.
  term is evaluated again under each tube's face, so its work is done once per tube.
  the command gives the step limit explicitly.
  the ≈3 ms floor at this scale), as the step counts, equal but for the +11, say they must be. *The generalization's run-time cost (D15).* In steps, exact:
  through two differently spelled arguments; a session-wide memo computed them once for the
  times, a millisecond more for the file. *Evaluation.* `nf n64k` 56.7 (57.4) ms core against 55.6
  to the numeral `pos N`, and — the direction hit-cover does not have — `negsuc N` through V's
  types and the transport exercises `coe` at composites (the hand-written rule) and at V (the
  unfolded body values is per definition being checked, not per session, so that every
  what the extra β-redex costs depends on how its result is consumed. In time:
  whole file, the per-task memo computes them once per proof.
  with itself n times *in the universe*, so the line is n V types joined by n formal composite
  writes, at two sizes each, whose cost moved with a change to the evaluator (`natural/README.md`).
  | case | AnTT | smalltt (one core) | Agda | Lean |
  | ForceTree 21 | 0.52, 0.22 GB | 2.9 (7.9), 2.5 GB | 4.7, 0.5 GB | 22, 4.1 GB |
  | ForceTree 23 | 2.0, 0.8 GB | 11 (32), 10 GB | 19, 1.9 GB | 101, 15 GB |
  | NatConv 10M | < 0.01 | 1.1 (1.6) | 29 | stack overflow |
  | NatConv 1M | < 0.01 s | 0.22 (0.11) | 2.9 | 39 |
  | stlc_lessimpl, 10k lines | 0.73 | 0.63 (0.43) | 40 | 22 |
  | stlc_small, 10k lines | 0.66 | 0.21 (0.16) | 34 | 7.0 |
  | TreeConv 22 | < 0.01 | 2.6 (3.5) | 8.0 | 0.01 |
  | vecTest | 0.02 | 0.04 (0.04) | 3.7 | 0.47 |
  |---|---|---|---|---|
  Σ_{k≤18} fib k = 6,764 of them, under `rec`'s methods), against exactly one where `add K zero`
# Benchmarks
(`workload/README.md`). `cross/` runs András Kovács's smalltt benchmarks and cctt's negPath on
(the composites and their eliminations are values held to the end), not stack.
- `cross/` — the cross-system comparison: smalltt's `conv_eval` (Church-numeral and Church-tree
- `heavy-cap.core.antt` — what an agreement premise costs where the cap is heavy everywhere:
- `hit-cover.core.antt` — higher inductive types: the parity of an n-fold loop
- `measure.sh BIN [RUNS]` — it stops at the row of accept fixtures today, since some of them want `--allow-axioms`;
- `memo-shared.core.antt` — the cost of the per-task glued memo (`docs/parallelism.md`: the memo of
- `nat-rec.core.antt` — unary naturals: `double` by the plain eliminator (`doubleE`) and by `rec`
- `natural/` (surface syntax; a project of its own over `lib`) — six programs of the kind a person naturally
- `negpath.core.antt` — cctt's `negPath` benchmark: transport of `true` along the path `ua not_equiv` composed
- `surface/nat-rec.antt` — the same benchmark in the surface language:
- `winding.sh BIN N…` (surface syntax, the library itself) — hit-cover's measurement with the
/usr/bin/time -f "%es %MKB" target/release/antt check bench/memo-shared.core.antt
/usr/bin/time -f "%es %MKB" target/release/antt nf --step-limit 1000000000 bench/negpath.core.antt t131k
/usr/bin/time -f "%es %MKB" target/release/antt nf bench/nat-rec.core.antt n64k  > /dev/null
/usr/bin/time -f "%es %MKB" target/release/antt nf bench/nat-rec.core.antt n64kR > /dev/null
0.09–0.11 s, 67 MB; `turn32k`/`turn32k1` (32,768 and 32,769 loops) 0.7–0.85 s, 440–480 MB — linear
0.13–0.14 s; per-task memo 1.26–1.48 s; memory equal (≈15 MB). So the price of per-task
0.69 s / 68 MB, 0.71 s / 75 MB, 0.84 s / 96 MB, 1.2 s / 160 MB under load, of which loading the library takes 0.66 s.
262,144: 8.1 s, 2.42 GB — linear, ≈31 µs and ≈9.2 KB of peak memory per composition step, which
86 MB; `rec` over `Below` 0.31–0.38 s, 142 MB — about 2.7× the time and 1.6× the memory, both
```
```
```
```
```
```
`antt check --timings` prints each item's step count beside its time. All but the texts under `surface/` and
`cross/` cases) is run with `--step-limit` given, since some pass the checker's default of fifty million per
`natural/` are written in the core text format, hence `.core.antt` (plain `.antt` is the surface
All figures here are preliminary.
AnTT and on smalltt, Agda, Lean 4 and cctt side by side (`cross/README.md`).
are fewer pages faulted in). For `n64k` the deep recursion is not evaluation but reading the 65,536-deep
built to be enormous (tens of millions of kernel steps: `negpath` from `t131k`, the larger
But for the table under `cross/`, the figures on this page were taken at different states of the old kernel, most of them early ones, and on different machines: run again before you quote one.
cached value's own read set and replay it into the task that hits — recording the hit alone
cargo build --release -p antt
CLOSED computation that many definitions look through — the case `parallelism.md` flags. A
compositions the transport builds before the read-back forces them, one link per step.
constant factor, not a change of complexity). `fib20` through `rec`: 0.01 s.
constructor, weak-head normal at once) and linear in the number of dependents for an expensive
eliminator depends on that declaration's interface), so a sound shared cache must store each
extrapolates (not measured, for want of memory) to ≈32 s and ≈9 GB at n = 2²⁰,
frames deep per `Below` level through the outermost `double`, 32,768 levels; its peak grew
frames of `eval`, `inst`, `force_thunk` and `elim_apply` (the compiler sizes a frame for the
from the 142 MB above to 327 MB as the cubical stages' Kan rules added their locals to the
generator — that the parallelism and incrementality measurements are taken on
How to run (release build; `nf` includes printing the numeral, the same work for both):
How to run: `/usr/bin/time -f "%es %MKB" target/release/antt nf bench/hit-cover.core.antt turn4096`.
How to run: `bench/winding.sh target/release/antt 100 1000 3000 10000`.
in n in both time and memory (≈ 26 µs and ≈ 13 KB per loop: one fhcom value, one fcom type, one
interleaved runs (0.31 → 0.25 s user, six pairs on a shared machine — fewer stack pages touched
is unchanged by it. The depth itself — recursion linear in the value — is what remains, and is
it is mostly the checker thread's *stack*, not the heap — the 1 GiB stack is committed page by
language; each of those two folders has its own project file). `workload/` is the
largest match arm, so every program paid for them), and fell to 246 MB when those arms were
linear in n (hypotheses are passed lazily, so `Below`'s tuple of all smaller results costs a
Measured (shared node: times are indicative, step counts exact): kernel steps for +N / −N — N=100: 12,177 / 15,475;
Measured (shared, lightly loaded), three runs: `turn4096`
Measured (shared, not idle; release build, 1 GiB kernel stack):
Measured idle, three runs each: plain eliminator 0.11–0.13 s,
Measured, three runs: session-wide memo
memoization is nil on the fixtures and on `nat-rec.core.antt` (every admitted body there is a λ or a
messages can be reproduced. The gate does not time them. A program here that is
moved out of line (`eval.rs`, the note on `Ev::eval`), with CPU time about 15 % lower in
multi-definition workload — a small hand-written cubical library and a dependency-graph
n = 1,024: 0.02–0.03 s, 12 MB; 8,192: 0.22–0.25 s, 78 MB; 131,072: 3.9–4.5 s, 1.21 GB;
N=1,000: 119,326 / 150,524; N=3,000: 357,348 / 450,546; N=10,000: 1,190,349 / 1,500,547, so linear in N; `antt nf`:
numeral back (`quote_in`), whose frame the same treatment did not shrink, so its peak, 74–75 MB,
of the same order. The memory is the chain of postponed
page as it is touched, and `%M` counts those pages. For `n64kR` the evaluator recurses ≈15
Programs for measuring the evaluator, kept beside the fixtures so that numbers quoted in commit
reads that evaluation would have made (a body whose value was computed through a data type's
shared cache is not a one-line fallback: a cache hit skips evaluating the body, and with it the
task; `cross/run.sh` does that through `ANTT_FLAGS`, and
the value-representation work's to address, not this file's.
V coercion and their thunks each), the answers `true` and `false`. The memory is heap this time
Where that memory goes (`measure.sh`, peak RSS, which does not move with load):
where the stage-2 prototype measured 26–39 s and 8.8 GB with hand-written rules and cctt itself is
would leave traces transitively incomplete.
