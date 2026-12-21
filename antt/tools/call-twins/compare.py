#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""compare.py BEFORE.tsv AFTER.tsv   (two tables of table.py, over the same texts)

Holds AFTER to BEFORE, declaration by declaration, and prints by class what moved. Exit status 1 if a BAR is broken:
  LOST      a declaration of a text with no hole that BEFORE admits and AFTER does not;
  PANIC     a text on which AFTER prints a panic, or gives no report, and BEFORE did not.
Counted, and no bar: declarations gained; sketches (texts with a hole) that stood and no longer stand; refusals whose kinds moved; admitted declarations whose body's hash
moved; steps, in sum and the largest rises."""

import sys
from collections import Counter


def load(p):
    return {
        (r[0], r[1]): r
        for r in (l.rstrip("\n").split("\t") for l in open(p, encoding="utf8"))
    }


a, b = load(sys.argv[1]), load(sys.argv[2])
ks = [k for k in a if k in b]


def short(k):
    return "/".join(k[0].split("/")[-2:]).replace(".antt", "") + ":" + k[1]


_sk = {}


def sketch(f):
    if f not in _sk:
        try:
            _sk[f] = any(
                "?" in l or "{!" in l
                for l in open(f, encoding="utf8")
                if not l.lstrip().startswith("--")
            )
        except OSError:
            _sk[f] = False
    return _sk[f]


# (The report's statuses: admitted, has-holes, unsolved, rejected, skipped. A sketch that leaves a blank unsolved beside its hole keeps 'has-holes', and antt exits 1 on it:
# it does not stand.)
stands = lambda r: r[2] == "admitted" or (r[2] == "has-holes" and r[8] == "0")
print(
    "declarations in both",
    len(ks),
    "| only before",
    len(a) - len(ks),
    "| only after",
    len(b) - len(ks),
)
lost = [k for k in ks if stands(a[k]) and not stands(b[k])]
lost_fin, lost_sk = (
