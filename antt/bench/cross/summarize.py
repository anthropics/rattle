#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Summarize run.sh's TSV into the tables the note quotes (bench/cross/README.md).

Usage: summarize.py OUT.tsv [OUT2.tsv …]   (several files are concatenated; same columns)

Per (system, case): the median, min and max of wall time over the repetitions that succeeded,
the median peak RSS, and how many runs failed or timed out. The per-definition cost is reported
as median(case) − median(base) for the same system — base is the prelude alone, so process
start-up, library loading and prelude checking cancel. run.sh names that case "base";
run_negpath.sh names it "<system>_base" and its cases "<system>_<form>_<n>", and each case is
matched to the base of its own kind, so the two runners' files may be summarized together. A row
where every repetition failed says why instead of giving a number; a row where some failed gives
the median of the rest and counts the failures. Output: a markdown table per quantity on stdout.
"""

import csv
import re
import statistics
import sys
from collections import defaultdict

ORDER = ["antt", "smalltt", "agda", "lean", "cctt"]


def load(paths):
    rows = []
    for p in paths:
        # detail fields are free text cut at a byte count: tolerate a split multibyte character,
        # and never let a quote character in them start a quoted field
        with open(p, encoding="utf-8", errors="replace") as f:
            for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
                rows.append(r)
    return rows


def main():
    rows = load(sys.argv[1:])
    by = defaultdict(list)
    for r in rows:
        by[(r["system"], r["case"])].append(r)
    systems = [s for s in ORDER if any(k[0] == s for k in by)] + sorted(
        {k[0] for k in by} - set(ORDER)
    )
    cases = []
    for r in rows:
        if r["case"] not in cases:
            cases.append(r["case"])

    def stats(sysname, case):
        rs = by.get((sysname, case), [])
        ok = [r for r in rs if r["exit"] == "0"]
        bad = [r for r in rs if r["exit"] != "0"]
        if not rs:
            return None
        walls = [float(r["wall_s"]) for r in ok]
        rss = [int(r["maxrss_kb"]) for r in ok]
        return {
            "n": len(ok),
            "bad": bad,
            "med": statistics.median(walls) if walls else None,
            "lo": min(walls) if walls else None,
            "hi": max(walls) if walls else None,
            "rss": statistics.median(rss) if rss else None,
        }

    def fail_text(st):
        kinds = set()
