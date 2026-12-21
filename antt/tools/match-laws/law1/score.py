#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""score.py ROOT LABEL [SET ...]: writes ROOT/score-LABEL.txt: one row a set, a sum line, why pairs were void or not asked, and the groups that DIFFER by kind of match.
If a file or a pair is lost, its first line says NO SCORE: a lost question is neither an answer nor a cure."""

import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .conv import tally
    from .sets import SETS
    from .verdicts import groups, load, row
except ImportError:  # run by its path
    from conv import tally
    from sets import SETS
    from verdicts import groups, load, row

root, label = sys.argv[1:3]
sets = sys.argv[3:] or SETS
H = (
    "set",
    "groups",
    "two",
    "ge2",
    "asked",
    "differ",
    "gdiff",
    "undec",
    "void",
    "notask",
    "lost",
    "lasked",
    "ldiffer",
    "lgdiff",
    "oasked",
    "odiffer",
)
F = "%-6s %7d %5d %7d %7d %7d %6d %5d %5d %6d %5d %7d %7d %6d %7d %7d"
lines = [F.replace("d", "s") % H]
tot = collections.Counter()
why = collections.Counter()
kinds = collections.Counter()
gk = collections.Counter()
errs = collections.Counter()
cl = collections.Counter()
for s in sets:
    res, bad = load(root, s, label)
    G = groups(res)
    two = sum(1 for g, ks in G.items() if row(g, ks, res)[0] == "TWO")
    ge2 = sum(1 for g, ks in G.items() if sum(res[k][0] == "admitted" for k in ks) >= 2)
    c, w, k, rows, prs = tally(root, s, label, write=False)
    gd = sum(1 for v in rows.values() if v[0] == "DIFFER")
    sg = len(set(p[0] for p in prs if p[3] == "DIFFER" and p[7] == "letter"))
    for x in ("letter", "gamma", "open", "regime", "text"):
        cl[x + " asked"] += c["CONVERT " + x] + c["DIFFER " + x]
        cl[x + " differ"] += c["DIFFER " + x]
    why.update(w)
    kinds.update(k)
    seen = set()
    for p in prs:
        if p[3] == "DIFFER":
            errs[p[4]] += 1
