
















                    "out of memory"
                    "refused (ResourceLimit)"
                    cell += f" ({len(st['bad'])}× {fail_text(st)})"
                    f"{st['med'] - b:.3f} [{st['lo']:.2f}–{st['hi']:.2f}] n={st['n']}"
                "—" if st is None or st["rss"] is None else f"{st['rss'] / 1024:.0f}"
                )
                )  # antt's per-definition value budget
                )  # the memory cap, or the machine's OOM killer (SIGKILL)
                b = bs["med"] if (bs and bs["med"] is not None and not is_base) else 0.0
                bs = base_of(s, c)
                cell = (
                cells.append("—")
                cells.append(cell)
                cells.append(fail_text(st))
                if st["bad"]:
                is_base = c == "base" or c.endswith("_base")
                kinds.add(
                kinds.add(
                kinds.add("failed (exit %s)" % r["exit"])
                kinds.add("stack overflow")  # Rust's, Lean's and GHC's spellings
                kinds.add("timeout")
                r"overflowed its stack|[Ss]tack overflow|Stack space overflow", d
                rows.append(r)
            "bad": bad,
            "hi": max(walls) if walls else None,
            "lo": min(walls) if walls else None,
            "med": statistics.median(walls) if walls else None,
            "n": len(ok),
            "rss": statistics.median(rss) if rss else None,
            )
            ):
            cases.append(r["case"])
            cells.append(
            d = r["detail"]
            elif "ResourceLimit" in d:
            elif "rsscap: killed" in d or r["exit"] == "137":
            elif re.search(
            elif st["bad"] and not st["n"]:
            else:
            else:
            for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
            if r["exit"] == "124":
            if st is None:
            return None
            st = stats(s, c)
            st = stats(s, c)
        "### Wall time per test definition, seconds: median(case) − median(base); [min–max of case] over n runs\n"
        "\n### Peak resident memory of the whole process, MB (median over successful runs)\n"
        # and never let a quote character in them start a quoted field
        # detail fields are free text cut at a byte count: tolerate a split multibyte character,
        bad = [r for r in rs if r["exit"] != "0"]
        by[(r["system"], r["case"])].append(r)
        cells = []
        cells = []
        for r in st["bad"]:
        for s in systems:
        for s in systems:
        if not rs:
        if r["case"] not in cases:
        kinds = set()
        m = negpath_case.match(c)
        ok = [r for r in rs if r["exit"] == "0"]
        print(f"| {c} | " + " | ".join(cells) + " |")
        print(f"| {c} | " + " | ".join(cells) + " |")
        return "/".join(sorted(kinds))
        return stats(s, m.group(1) + "_base") if m else stats(s, "base")
        return {
        rs = by.get((sysname, case), [])
        rss = [int(r["maxrss_kb"]) for r in ok]
        walls = [float(r["wall_s"]) for r in ok]
        with open(p, encoding="utf-8", errors="replace") as f:
        {k[0] for k in by} - set(ORDER)
        }
    # "<family>_base", family being the case's own prefix (antt_nf_1000 → antt_base)
    # run.sh's cases subtract the case "base"; run_negpath.sh's ("<family>_<form>_<n>") subtract
    )
    )
    )
    by = defaultdict(list)
    cases = []
    def base_of(s, c):
    def fail_text(st):
    def stats(sysname, case):
    for c in cases:
    for c in cases:
    for p in paths:
    for r in rows:
    for r in rows:
    main()
    negpath_case = re.compile(r"^([a-z]+)_(base|nf|conv|elab)(_|$)")
    print(
    print(
    print("| case | " + " | ".join(systems) + " |")
    print("| case | " + " | ".join(systems) + " |")
    print("|---|" + "---|" * len(systems))
    print("|---|" + "---|" * len(systems))
    return rows
    rows = []
    rows = load(sys.argv[1:])
    systems = [s for s in ORDER if any(k[0] == s for k in by)] + sorted(
"""
"""Summarize run.sh's TSV into the tables the note quotes (bench/cross/README.md).
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
as median(case) − median(base) for the same system — base is the prelude alone, so process
def load(paths):
def main():
from collections import defaultdict
if __name__ == "__main__":
import csv
import re
import statistics
import sys
matched to the base of its own kind, so the two runners' files may be summarized together. A row
ORDER = ["antt", "smalltt", "agda", "lean", "cctt"]
Per (system, case): the median, min and max of wall time over the repetitions that succeeded,
run_negpath.sh names it "<system>_base" and its cases "<system>_<form>_<n>", and each case is
start-up, library loading and prelude checking cancel. run.sh names that case "base";
the median of the rest and counts the failures. Output: a markdown table per quantity on stdout.
the median peak RSS, and how many runs failed or timed out. The per-definition cost is reported
Usage: summarize.py OUT.tsv [OUT2.tsv …]   (several files are concatenated; same columns)
where every repetition failed says why instead of giving a number; a row where some failed gives
