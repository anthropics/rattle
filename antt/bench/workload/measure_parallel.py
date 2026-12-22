















                        else float("nan")
                        if s[0][1]
                        statistics.median(x[1][k] for x in s)
                    )
                    0 if b == a.old else j,
                    a.runs,
                    f"{med(0):.2f}",
                    f"{med(1):.2f}",
                    f"{med(2):.2f}",
                    f"{med(3):.0f}",
                    f"{med(4):.0f}",
                    f"{med(5):.2f}",
                    f"{med(6):.2f}",
                    f"{med(7):.0f}",
                    f"{statistics.median(x[0] for x in s):.2f}",
                    items,
                    label,
                    proc, summ, items = run_once(c[0], c[1], f)
                    return (
                    samples[c].append((proc, summ))
                [sys.executable, str(gen / "copies.py"), str(allf), str(k)],
                [sys.executable, str(gen / "fan.py"), str(n)],
                ]
                capture_output=True,
                capture_output=True,
                check=True,
                check=True,
                configs.append((a.old, None))
                def med(k: int, s: list = s) -> float:
                for c in configs:
                print("\t".join(str(x) for x in row), file=out, flush=True)
                row = [
            ).stdout
            ).stdout
            [sys.executable, str(ROOT / "bench" / "wide-data.py"), "800"],
            capture_output=True,
            check=True,
            configs: list[tuple[str, int | None]] = [(a.bin, j) for j in threads]
            for (b, j), s in samples.items():
            for _ in range(a.runs):
            if a.old:
            items = 0
            samples: dict[tuple[str, int | None], list] = {c: [] for c in configs}
            subprocess.run(
            subprocess.run(
        )
        )
        ).stdout
        [--old OLD_BIN] [--out results.tsv]
        [sys.executable, str(HERE / "assemble.py")], check=True, capture_output=True
        files.append((f"All×{k}", p))
        files.append((f"Fan{n}", p))
        files.append((f"workload/{name}", HERE / f"{name}.core.antt"))
        for label, f in inputs(Path(td)):
        p = tmp / f"Copies{k}.core.antt"
        p = tmp / f"Fan{n}.core.antt"
        p.write_bytes(
        p.write_bytes(
        return proc_ms, None, items
        subprocess.run(
        sys.exit(f"{' '.join(cmd)} exited {r.returncode}:\n{r.stderr[-2000:]}")
        sys.exit(f"{' '.join(cmd)}: no --timings summary line in:\n{r.stderr[-1000:]}")
    )
    )
    a = ap.parse_args()
    allf = HERE / "All.core.antt"
    ap = argparse.ArgumentParser()
    ap.add_argument("--old")
    ap.add_argument("--out", default="-")
    ap.add_argument("--runs", type=int, default=7)
    ap.add_argument("--threads", default="1,2,4,8,16,32")
    ap.add_argument("bin")
    bin_: str, j: int | None, f: Path
    cmd = [bin_, "check", "--timings"] + (["-j", str(j)] if j else []) + [str(f)]
    cols = "file items threads runs proc_ms wall_ms prep_ms check_ms used_threads started sum_check_ms crit_ms rss_mb"
    files.append(("fixture/Nat", ROOT / "fixtures/accept/signatures/Nat.core.antt"))
    files.append(("fixture/Torus", ROOT / "fixtures/accept/hits/Torus.core.antt"))
    files.append(("Wide800", p))
    files.append(("workload/All", allf))
    files: list[tuple[str, Path]] = []
    for k in (2, 4, 8, 16):
    for n in (256, 1024, 4096):
    for name in ("Path", "Nat", "GroupoidLaws", "HLevels", "List"):
    gen = HERE / "gen"
    if j is None:
    if m is None:
    if r.returncode != 0:
    items = sum(1 for line in r.stdout.splitlines()[1:] if line.strip())
    m = SUMMARY.search(r.stderr)
    main()
    out = sys.stdout if a.out == "-" else open(a.out, "w")
    p = tmp / "Wide800.core.antt"
    p.write_bytes(
    print("\t".join(cols.split()), file=out, flush=True)
    proc_ms = (time.perf_counter() - t0) * 1e3
    python3 bench/workload/measure_parallel.py BIN [--runs 7] [--threads 1,2,4,8,16,32]
    r = subprocess.run(cmd, capture_output=True, text=True)
    r": ([\d.]+) ms wall — prepared in ([\d.]+) ms; checked in ([\d.]+) ms by (\d+) thread\(s\) "
    r"\((\d+) of \d+ helpers started\) \(Σ check ([\d.]+) ms, ×[\d.]+ of wall; "
    r"critical path ([\d.]+) ms\); peak RSS (\d+) MB"
    return files
    return proc_ms, tuple(float(x) for x in m.groups()), items
    subprocess.run(
    t0 = time.perf_counter()
    threads = [int(x) for x in a.threads.split(",")]
    with tempfile.TemporaryDirectory() as td:
"""
"""Measure what the parallel checker's pool buys (docs/parallelism.md, stage two).
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
) -> tuple[float, tuple[float, ...] | None, int]:
def inputs(tmp: Path) -> list[tuple[str, Path]]:
def main() -> None:
def run_once(
For each input file and each
from pathlib import Path
generated ones (renamed copies of All.core.antt, fans, a wide data type) and two tiny fixtures.
HERE = Path(__file__).resolve().parent  # bench/workload
if __name__ == "__main__":
import argparse
import re
import statistics
import subprocess
import sys
import tempfile
import time
load's wall, preparing (Phase A, one thread), checking (Phase B), threads that took part, the
N = 0 for the same files, the baseline for "what does having a pool at all cost a small file".
Nothing here is part of the gate.
OLD_BIN, if given, is a binary without the pool (part B's): its process wall is reported under
process's wall time (measured around the subprocess), and from the binary's own summary line the
ROOT = HERE.parent.parent  # the antt workspace
SUMMARY = re.compile(
summed per-item check time, the critical path, and peak RSS. Inputs are the workload files, the
thread count N it runs `antt check --timings -j N FILE` RUNS times and reports medians of: the
Thread counts are interleaved within each round so that drift on a shared machine spreads evenly.
