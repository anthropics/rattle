













                     from it verbatim up to their first test section, so the Lean and Agda
                     programs are András Kovács's own, not re-typed here)
                    "agda": f"convn{n} : Eq n{n} n{n}b; convn{n} = refl\n",
                    "agda": f"convt{k} : Eq t{k} t{k}b; convt{k} = refl\n",
                    "agda": f"forcet{k} : Eq (toIBool (forceTree t{k})) itrue; forcet{k} = refl\n",
                    "antt": f"convn{n} : Eq {{3}} Nat n{n} n{n}b\nconvn{n} = refl {{3}} Nat n{n}\n",
                    "antt": f"convt{k} : Eq {{2}} Tree t{k} t{k}b\nconvt{k} = refl {{2}} Tree t{k}\n",
                    "antt": f"forcet{k} : Eq {{1}} Bool (forceTree t{k}) true\nforcet{k} = refl {{1}} Bool true\n",
                    "lean": f"def convn{n} : CEq n{n} n{n}b := crefl\n",
                    "lean": f"def convt{k} : CEq t{k} t{k}b := crefl\n",
                    "lean": f"theorem forcet{k} : forceTree t{k} = true := by decide +kernel\n",
                    "lean": f"theorem forcet{k} : forceTree t{k} = true := rfl\n",
                    "smalltt": f"convn{n} : Eq n{n} n{n}b = refl\n",
                    "smalltt": f"convt{k} : Eq t{k} t{k}b = refl\n",
                    "smalltt": f"forcet{k} : Eq (forceTree t{k}) true = refl\n",
                    # elaborator-side conversion (Meta.isDefEq) on top of the kernel's re-check.
                    # elaborator-side defeq); the _rfl variant below is what one writes first and costs an
                    # Lean: `decide +kernel` has the kernel alone evaluate the boolean (one evaluation, no
                continue
                f"convn{n}",
                f"convt{k}",
                f"forcet{k}",
                f"forcet{k}_rfl",
                f.write(pre + "\n" + bodies[sys_name])
                os.path.join(HERE, "conv_eval.prelude.core.antt"), encoding="utf-8"
                {
                {
                {
                {
                },
                },
                },
                },
            ".core.antt",
            (
            (
            (
            (
            )
            )
            )
            )
            ).read(),
            + "".join(b["antt"] for _, b in cases() if "antt" in b)
            + "\n"
            f.write(pre)
            if sys_name not in bodies:
            open(
            preludes["antt"][0]
            with open(os.path.join(d, cid + ext), "w", encoding="utf-8") as f:
        "agda": (prelude(bench_dir, "conv_eval.agda", "-- Nat conversion"), ".agda"),
        "antt": (
        "lean": (prelude(bench_dir, "conv_eval.lean", "-- Nat conversion"), ".lean"),
        "smalltt": (prelude(bench_dir, "conv_eval.stt", "-- Warmup"), ".stt"),
        # against true. The Agda file routes the Church boolean through a two-constructor data
        # antt and smalltt converting the Church boolean against true forces the same fold.
        # Forcing a complete Church tree by folding conjunction over it, decided by conversion
        # smalltt's own file times every case in one load through its [elabtime] annotations;
        # the per-case files are for the subtraction method, same as the others
        # type (toIBool) to make Agda compute it; Lean's forceTree already lands in its Bool; in
        )
        )
        )
        )
        )
        ),
        d = os.path.join(out_dir, sys_name)
        f.write(
        for cid, bodies in cases():
        os.makedirs(d, exist_ok=True)
        os.path.join(out_dir, "antt", "all.core.antt"), "w", encoding="utf-8"
        out.append(
        out.append(
        out.append(
        out.append(
        src = f.read()
        sys.exit(__doc__)
        with open(os.path.join(d, "base" + ext), "w", encoding="utf-8") as f:
    # and antt's all-in-one file, for antt check --timings (per-item kernel time, no subtraction)
    # cut at the start of the comment line holding the marker
    ) as f:
    bench_dir, out_dir = sys.argv[1], sys.argv[2]
    for k in TREE:
    for k in TREE:
    for k in TREE:
    for n in NAT:
    for sys_name, (pre, ext) in preludes.items():
    i = src.index(marker)
    i = src.rfind("\n", 0, i) + 1
    if len(sys.argv) != 3:
    main()
    out = []
    preludes = {
    print(" ".join(c for c, _ in cases()))
    return out
    return src[:i]
    with open(
    with open(os.path.join(bench_dir, name), encoding="utf-8") as f:
    }
  OUT_DIR            receives antt/, lean/, agda/, smalltt/ with base.* and one file per case
  SMALLTT_BENCH_DIR  smalltt's bench/ directory (conv_eval.lean and conv_eval.agda are taken
"""
"""Generate the per-case benchmark files for the cross-system comparison (bench/cross/README.md).
# Modified by Anthropic, 2026-12-13
#!/usr/bin/env python3
def cases():
def main():
def prelude(bench_dir, name, marker):
generation makes the run scriptable and the inputs auditable.
HERE = os.path.dirname(os.path.abspath(__file__))
if __name__ == "__main__":
import os
import sys
NAT = ["1M", "5M", "10M"]
of that one definition in that system, start-up and prelude checking canceled out. This is the
One case = the shared prelude of a benchmark + exactly one test definition, for each system, so
same thing smalltt's tables measure (its author uncommented one line at a time); doing it by file
that (whole-process time of the case file) − (whole-process time of the prelude alone) is the cost
TREE = [15, 18, 19, 20, 21, 22, 23]
Usage: gen.py SMALLTT_BENCH_DIR OUT_DIR
