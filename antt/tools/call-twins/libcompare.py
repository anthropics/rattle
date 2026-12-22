






        (a[k][7], b[k][7])
        for k in ks
        for r in (l.rstrip("\n").split("\t") for l in open(p, encoding="utf8"))
        if a[k][6] != "0" and b[k][6] != "0" and a[k][7] != b[k][7]
        tuple(r[:6]): r
    "admitted, or standing with the hole: before",
    "after",
    "gained",
    "kinds moved",
    "LOST",
    "PANIC new",
    "| after",
    "| before",
    ).most_common(8),
    [at(k) + (b[k][7],) for k in lost][:20],
    [at(k) for k in gained][:10],
    [at(k) for k in panics][:8],
    Counter(
    Counter((k[5], a[k][7]) for k in gained).most_common(8),
    Counter((k[5], b[k][7]) for k in lost).most_common(8),
    len(gained),
    len(lost),
    len(panics),
    return {
    sum(1 for k in ks if a[k][6] == "0"),
    sum(1 for k in ks if a[k][8]),
    sum(1 for k in ks if b[k][6] == "0"),
    sum(1 for k in ks if b[k][8]),
    }
"""libcompare.py BEFORE.tsv AFTER.tsv   (two tables of libtwins.py, over the same ROOT)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
)
)
)
a, b = load(sys.argv[1]), load(sys.argv[2])
at = lambda k: (k[1].split("/")[-1], k[2], k[4], k[5])
def load(p):
from collections import Counter
gained = [k for k in ks if a[k][6] != "0" and b[k][6] == "0"]
import sys
ks = [k for k in a if k in b]
lost = [k for k in ks if a[k][6] == "0" and b[k][6] != "0"]
panics = [k for k in ks if b[k][8] and not a[k][8]]
print(
print(
print(
print(
print(
print("twins in both", len(ks), "| by project", Counter(k[0] for k in ks).most_common())
Prints what moved, twin by twin. Exit status 1 if a twin that BEFORE admits, or lets stand with its hole, is refused AFTER, or if a panic is new."""
sys.exit(1 if lost or panics else 0)
