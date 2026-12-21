#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Measure what the parallel checker's pool buys (docs/parallelism.md, stage two).
For each input file and each
thread count N it runs `antt check --timings -j N FILE` RUNS times and reports medians of: the
process's wall time (measured around the subprocess), and from the binary's own summary line the
load's wall, preparing (Phase A, one thread), checking (Phase B), threads that took part, the
summed per-item check time, the critical path, and peak RSS. Inputs are the workload files, the
generated ones (renamed copies of All.core.antt, fans, a wide data type) and two tiny fixtures.
Thread counts are interleaved within each round so that drift on a shared machine spreads evenly.

    python3 bench/workload/measure_parallel.py BIN [--runs 7] [--threads 1,2,4,8,16,32]
        [--old OLD_BIN] [--out results.tsv]

OLD_BIN, if given, is a binary without the pool (part B's): its process wall is reported under
N = 0 for the same files, the baseline for "what does having a pool at all cost a small file".
Nothing here is part of the gate.
"""

import argparse
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent  # bench/workload
ROOT = HERE.parent.parent  # the antt workspace

SUMMARY = re.compile(
    r": ([\d.]+) ms wall — prepared in ([\d.]+) ms; checked in ([\d.]+) ms by (\d+) thread\(s\) "
    r"\((\d+) of \d+ helpers started\) \(Σ check ([\d.]+) ms, ×[\d.]+ of wall; "
    r"critical path ([\d.]+) ms\); peak RSS (\d+) MB"
)


def inputs(tmp: Path) -> list[tuple[str, Path]]:
    gen = HERE / "gen"
    subprocess.run(
        [sys.executable, str(HERE / "assemble.py")], check=True, capture_output=True
    )
    allf = HERE / "All.core.antt"
    files: list[tuple[str, Path]] = []
    for name in ("Path", "Nat", "GroupoidLaws", "HLevels", "List"):
        files.append((f"workload/{name}", HERE / f"{name}.core.antt"))
    files.append(("workload/All", allf))
    for k in (2, 4, 8, 16):
        p = tmp / f"Copies{k}.core.antt"
        p.write_bytes(
            subprocess.run(
                [sys.executable, str(gen / "copies.py"), str(allf), str(k)],
                check=True,
                capture_output=True,
            ).stdout
        )
        files.append((f"All×{k}", p))
    for n in (256, 1024, 4096):
        p = tmp / f"Fan{n}.core.antt"
        p.write_bytes(
            subprocess.run(
                [sys.executable, str(gen / "fan.py"), str(n)],
                check=True,
                capture_output=True,
            ).stdout
        )
        files.append((f"Fan{n}", p))
    p = tmp / "Wide800.core.antt"
    p.write_bytes(
        subprocess.run(
            [sys.executable, str(ROOT / "bench" / "wide-data.py"), "800"],
            check=True,
            capture_output=True,
        ).stdout
