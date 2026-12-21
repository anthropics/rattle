#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""libcompare.py BEFORE.tsv AFTER.tsv   (two tables of libtwins.py, over the same ROOT)

Prints what moved, twin by twin. Exit status 1 if a twin that BEFORE admits, or lets stand with its hole, is refused AFTER, or if a panic is new."""

import sys
from collections import Counter


def load(p):
    return {
        tuple(r[:6]): r
        for r in (l.rstrip("\n").split("\t") for l in open(p, encoding="utf8"))
    }


a, b = load(sys.argv[1]), load(sys.argv[2])
ks = [k for k in a if k in b]
at = lambda k: (k[1].split("/")[-1], k[2], k[4], k[5])
print("twins in both", len(ks), "| by project", Counter(k[0] for k in ks).most_common())
print(
    "admitted, or standing with the hole: before",
    sum(1 for k in ks if a[k][6] == "0"),
    "| after",
    sum(1 for k in ks if b[k][6] == "0"),
)
lost = [k for k in ks if a[k][6] == "0" and b[k][6] != "0"]
gained = [k for k in ks if a[k][6] != "0" and b[k][6] == "0"]
