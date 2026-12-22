



                    "(suc zero)",
                    continue
                    count=1,
                    l[c:],
                    r"(?<![^\s()\[\]{},;.])zero(?![^\s()\[\]{},;.])",
                "\n".join(lines)
                )
                break
                c = l.find("=")
                continue
                edits += 1
                if c < 0 or not word("zero", l[c:]):
                l = lines[i]
                lines[i] = l[:c] + re.sub(
                o.write("%s__%s\t%s__%s\t%s\t%s\n" % (s, d, s, g, first, k))
            )
            cand.append((s, p[0], p[1], p[2]))
            dst = os.path.join(O, "%s__%s" % (s, d))
            for i in range(m.first + 1, m.last):
            if m is None or m.mut:
            m = defs.get(k)
            open(os.path.join(dst, "Lib.antt"), "w", encoding="utf8").write(
            os.makedirs(dst)
            pick.append(by[s].pop())
            shutil.copy(os.path.join(src, "antt-project.json"), dst)
        continue
        edits = 0
        for g, first, k in L:
        if by[s]:
        if edits:
        if p[3] == "CONVERT":
        lines, defs = read_defs(text)
        p = l.rstrip("\n").split("\t")
        src = os.path.join(root, s, d)
        text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
        tried += edits
    "candidates", len(cand), "drawn", len(pick), "mutated", tried, "folders", len(fold)
    by[c[0]].append(c)
    f = os.path.join(root, "pairs-%s-%s.tsv" % (s, label))
    fold[(s, g.split("/")[0])].append((g, first, k))
    for (s, d), L in sorted(fold.items()):
    for l in open(f, encoding="utf8"):
    for s in list(by):
    from .mkconv import read_defs, word
    from .sets import SETS
    from mkconv import read_defs, word
    from sets import SETS
    if not os.path.exists(f):
"""
"""plantm.py ROOT LABEL OUT N: a mutation test of the comparer. Draws N pairs that CONVERT under LABEL, spread over the sets, and writes OUT/plantm:
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
admitted must come out DIFFER against the first member, or the comparer cannot see a change of body. Writes OUT/plantm-list.tsv: folder, group, first, k.
by = collections.defaultdict(list)
cand = []
except ImportError:  # run by its path
fold = collections.defaultdict(list)
for c in cand:
for s in SETS:
for s, g, first, k in pick:
import collections
import os
import random
import re
import shutil
import sys
n = int(n)
O = os.path.join(out, "plantm")
pick = []
print(
rnd = random.Random(1111)
rnd.shuffle(cand)
root, label, out, n = sys.argv[1:5]
shutil.rmtree(O, ignore_errors=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
the same texts with the k-th member's body changed, 'zero' to '(suc zero)' in one right-hand side. Run the set as any other: a mutant that is still
tried = 0
try:
while len(pick) < n and any(by.values()):
with open(os.path.join(out, "plantm-list.tsv"), "w") as o:
