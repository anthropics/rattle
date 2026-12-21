#!/usr/bin/env python3
# Modified by Anthropic, 2026-12-13

"""Generate the per-case benchmark files for the cross-system comparison (bench/cross/README.md).

One case = the shared prelude of a benchmark + exactly one test definition, for each system, so
that (whole-process time of the case file) − (whole-process time of the prelude alone) is the cost
of that one definition in that system, start-up and prelude checking canceled out. This is the
same thing smalltt's tables measure (its author uncommented one line at a time); doing it by file
generation makes the run scriptable and the inputs auditable.

Usage: gen.py SMALLTT_BENCH_DIR OUT_DIR
  SMALLTT_BENCH_DIR  smalltt's bench/ directory (conv_eval.lean and conv_eval.agda are taken
                     from it verbatim up to their first test section, so the Lean and Agda
                     programs are András Kovács's own, not re-typed here)
  OUT_DIR            receives antt/, lean/, agda/, smalltt/ with base.* and one file per case
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

NAT = ["1M", "5M", "10M"]
TREE = [15, 18, 19, 20, 21, 22, 23]


def cases():
    out = []
    for n in NAT:
        out.append(
            (
                f"convn{n}",
                {
                    "antt": f"convn{n} : Eq {{3}} Nat n{n} n{n}b\nconvn{n} = refl {{3}} Nat n{n}\n",
                    "lean": f"def convn{n} : CEq n{n} n{n}b := crefl\n",
                    "agda": f"convn{n} : Eq n{n} n{n}b; convn{n} = refl\n",
                    "smalltt": f"convn{n} : Eq n{n} n{n}b = refl\n",
                },
            )
        )
    for k in TREE:
        out.append(
            (
                f"convt{k}",
                {
                    "antt": f"convt{k} : Eq {{2}} Tree t{k} t{k}b\nconvt{k} = refl {{2}} Tree t{k}\n",
                    "lean": f"def convt{k} : CEq t{k} t{k}b := crefl\n",
                    "agda": f"convt{k} : Eq t{k} t{k}b; convt{k} = refl\n",
                    "smalltt": f"convt{k} : Eq t{k} t{k}b = refl\n",
                },
            )
        )
    for k in TREE:
        # Forcing a complete Church tree by folding conjunction over it, decided by conversion
        # against true. The Agda file routes the Church boolean through a two-constructor data
        # type (toIBool) to make Agda compute it; Lean's forceTree already lands in its Bool; in
        # antt and smalltt converting the Church boolean against true forces the same fold.
        out.append(
            (
                f"forcet{k}",
                {
                    "antt": f"forcet{k} : Eq {{1}} Bool (forceTree t{k}) true\nforcet{k} = refl {{1}} Bool true\n",
                    # Lean: `decide +kernel` has the kernel alone evaluate the boolean (one evaluation, no
                    # elaborator-side defeq); the _rfl variant below is what one writes first and costs an
                    # elaborator-side conversion (Meta.isDefEq) on top of the kernel's re-check.
                    "lean": f"theorem forcet{k} : forceTree t{k} = true := by decide +kernel\n",
