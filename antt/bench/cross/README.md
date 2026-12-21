# Cross-system comparison: AnTT against smalltt, Agda, Lean 4 and cctt

Scripts and transcriptions for running András Kovács's [smalltt benchmark programs](https://github.com/AndrasKovacs/smalltt#benchmarks)
and cctt's negPath benchmark on AnTT and on the other systems, on one machine, as fresh processes,
plus antt-only rows on this tree's real code for comparing AnTT with itself over time (`real.sh`).
Not part of the gate. `../README.md` has the table of results. This directory is
what reproduces them.

What is here:

- `conv_eval.prelude.core.antt` — smalltt's `bench/conv_eval` (Church naturals and complete
  Church binary trees) in the core format, every argument explicit, universe levels as in the
  Lean version of the file, terms as in smalltt's and Agda's (the η-short `mul`; see the file's
  header).
- `gen.py SMALLTT_BENCH_DIR OUT` — writes `OUT/{antt,lean,agda,smalltt}/`: `base.*` (the prelude
  alone), one file per test case (prelude + that one definition), and `antt/all.core.antt` (every
  case in one file, for `antt check --timings`). Keep `OUT` outside the AnTT source tree — the
  crate's tests load every `*.antt` under `fixtures/` and `bench/`. The Lean, Agda and smalltt
  preludes are Kovács's own files cut at their first test section; the NatConv and TreeConv test
  lines are his (commented out in the Lean and Agda files, live in smalltt's, minus the timing
  annotation); ForceTree is decided by conversion against `true` in AnTT, smalltt (his was an
  `[nftime]` normalization) and Agda (his `toIBool` line), and by `decide +kernel` in Lean (his
  was `#reduce`), with `forcetN_rfl` the `rfl` spelling, which also runs the elaborator's check and
  takes minutes, so `run.sh` runs it only when named. Cases: `convn{1M,5M,10M}` (NatConv),
  `convt{15…23}` (TreeConv), `forcet{15…23}` (ForceTree). Mind that Lean's
  NatConv/TreeConv lines (`def … := crefl`) time its elaborator — its kernel decides both by lazy
  unfolding in milliseconds. The meta-variable rows (TreeConvM) still wait for the elaborator's unsolved-meta
  conversion; `asymptotics` and the `stlc_small`/`stlc_lessimpl` files are `gen_elab.py`'s, below.
- `gen_negpath.py ANTT_BENCH_DIR CCTT_DIR OUT` — cctt's negPath (coerce `true` through the n-fold
  composite of the univalence path of `not`) at n = 10³…10⁶ for AnTT (prelude of
  `../negpath.core.antt`, decimal numerals, an `nf` and a conversion spelling), cctt (files written
  into its `tests/bench/`, which they import from; `nf`, bare elaboration and conversion
  spellings) and cubical Agda (cctt's `agda/BoolBench.agda` against the cubical library, with an
  `.agda-lib` beside it).
- `gen_elab.py SMALLTT_BENCH_DIR OUT` — the elaboration benchmarks, for AnTT's surface language:
  smalltt's `stlc_small` and `stlc_lessimpl` as one copy and at 5k and 10k lines (96/192 and
  40/80 copies of `stlc_small.antt.block` / `stlc_lessimpl.antt.block`, AnTT transcriptions with
  binder types written, his Lean files' universe levels and every definition an `abbrev`, so that it
  unfolds as in the other systems); `asymptotics`' vecTest (960 nested
  conses) and depth series of its two sharing tests, pairTest and idTest, up to smalltt's
  sizes — AnTT's `asymptotics` prelude has the shape of his Lean file (the vector
  algebra takes its length index explicitly, `Pair` is level-polymorphic) because AnTT has no
  implicit function types, and the test terms are `let`-bound in a definition of type `Unit`
  because AnTT has no signature-less definitions; Kovács's Lean, Agda and smalltt files are copied
  in unchanged (smalltt's asymptotics cut to one test per file), plus a one-declaration `base.*`
  per system. `run.sh` runs this directory like the
