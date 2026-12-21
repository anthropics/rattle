#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""plantm.py ROOT LABEL OUT N: a mutation test of the comparer. Draws N pairs that CONVERT under LABEL, spread over the sets, and writes OUT/plantm:
the same texts with the k-th member's body changed, 'zero' to '(suc zero)' in one right-hand side. Run the set as any other: a mutant that is still
admitted must come out DIFFER against the first member, or the comparer cannot see a change of body. Writes OUT/plantm-list.tsv: folder, group, first, k.
"""

import collections
import os
import random
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .mkconv import read_defs, word
    from .sets import SETS
except ImportError:  # run by its path
    from mkconv import read_defs, word
    from sets import SETS

root, label, out, n = sys.argv[1:5]
n = int(n)
rnd = random.Random(1111)
cand = []
for s in SETS:
    f = os.path.join(root, "pairs-%s-%s.tsv" % (s, label))
    if not os.path.exists(f):
        continue
    for l in open(f, encoding="utf8"):
        p = l.rstrip("\n").split("\t")
        if p[3] == "CONVERT":
            cand.append((s, p[0], p[1], p[2]))
rnd.shuffle(cand)
by = collections.defaultdict(list)
for c in cand:
    by[c[0]].append(c)
pick = []
while len(pick) < n and any(by.values()):
    for s in list(by):
