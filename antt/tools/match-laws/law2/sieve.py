#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sieve.py WORK LABEL OUTDIR : more questions about the failures that sort.py excused in the set old under WORK.
# WHY: the sorter's X14 label goes by the KIND OF σ ALONE, so a fault at such a σ is hidden from the score. This asks what 1.4 does not excuse.
# For every TERM failure under LABEL in the V grid (set old) that the sorter put under X14: questions at CANONICAL arguments: the instance and the base at σ, both at a closed value of the scrutinee
# (own binders stay open). 1.4 allows M′ ≢ M[σ] at an OPEN scrutinee; at a constructor the two must agree, whatever the step. Beside each failing label, its mirror at oA := ℕ, as a control.
# Writes set OUTDIR/z/<folder>/Lib.antt with only the units of the chosen families, and z-meta.json.
import collections
import json
import os
import random
import re
import sys

H = sys.argv[1].rstrip("/") + "/"
W = "old"
L = sys.argv[2]
ROOT = sys.argv[3].rstrip("/") + "/"
OUT = ROOT + "z/"
meta = {m["fid"]: m for m in json.load(open(H + W + "/meta.json"))}
rows = [l.rstrip("\n").split("\t") for l in open(H + W + "/fails-" + L + ".tsv")]
want = collections.defaultdict(set)
for r in rows:
    if r[0] == "TERM" and r[1].startswith("X14"):
        want[int(r[4])].add(r[5])
for fid, ls in list(want.items()):
    for p in meta[fid]["parts"][1:]:
        if p["sub"][0] == "oA" and p["sub"][2] == "ℕ":
            ls.add(p["label"])
print("families", len(want), "labels", sum(len(v) for v in want.values()))


def split_top(s, sep):
    out = []
    d = 0
    cur = ""
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{":
            d += 1
        if c in ")]}":
            d -= 1
        if d == 0 and s.startswith(sep, i):
            out.append(cur)
            cur = ""
            i += len(sep)
            continue
        cur += c
        i += 1
    out.append(cur)
    return out


def args_of(st):
    return [a for a in split_top(st, " ") if a]


def values(f, st):
    a = args_of(st)
    a[0]
    fam = f["fam"]
    if fam == "A":
        i = a[2]
        z = lambda n: "aV0 %s %s" % (i, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "aV1 %s (%s)" % (i, z("zero")),
            "aV1 %s (%s)" % (i, z("(suc zero)")),
            "aV1 %s (aV1 %s (%s))" % (i, i, z("zero")),
        ]
    if fam == "B":
        i, k = a[2], a[3]
        z = lambda n: "bV0 %s %s %s" % (i, k, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "bV1 %s %s (%s)" % (i, k, z("zero")),
            "bV1 %s %s (%s)" % (i, k, z("(suc zero)")),
            "bV1 %s %s (bV1 %s %s (%s))" % (i, k, i, k, z("zero")),
        ]
    if fam == "Bd":
        i, k = a[2], a[3]
        return [
            "bdV0 %s %s zero" % (i, k),
            "bdV0 %s %s (suc zero)" % (i, k),
            "bdV1 %s" % i,
        ]
    if fam == "C":
        p, i = a[2], a[3]
        z = lambda n: "cV0 %s %s" % (i, n)
        return [
            z("zero"),
            z("(suc zero)"),
            "cV1 %s (%s)" % (i, z("zero")),
            "cV1 %s (%s)" % (i, z("(suc zero)")),
            "cV1 %s (cV1 %s (%s))" % (i, i, z("zero")),
        ]
    if fam == "Cd":
        p, i = a[2], a[3]
        return ["cdV0 %s zero" % i, "cdV0 %s (suc zero)" % i, "cdV1 (hV %s)" % p]
    if fam == "D":
        p = a[2]
        h = "dV0 (hV %s)" % p
        return [
            h,
            "dV1 (aV0 %s zero) (%s)" % (p, h),
            "dV1 (aV0 %s (suc zero)) (%s)" % (p, h),
            "dV1 (aV1 %s (aV0 %s zero)) (%s)" % (p, p, h),
            "dV1 (aV1 %s (aV1 %s (aV0 %s zero))) (%s)" % (p, p, p, h),
            "dV1 (aV0 %s zero) (dV1 (aV0 %s zero) (%s))" % (p, p, h),
        ]
    return []


by = collections.defaultdict(list)
for fid in want:
    by[meta[fid]["folder"]].append(fid)
units = {}
cnt = collections.Counter()
files = {}
EL = re.compile(r"^  e(\d+)-(\S+) : IdR \((.*)\) (g\d+-\S+) \((g\d+-b .*)\)$")
BLOCK = ("module _ ", "mod _ ")
zmeta = []
