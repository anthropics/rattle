














                "?" in l or "{!" in l
                for l in open(f, encoding="utf8")
                if not l.lstrip().startswith("--")
            (int(b[k][i]) - int(a[k][i]), short(k), a[k][i], b[k][i])
            )
            _sk[f] = any(
            _sk[f] = False
            for k in both
            if int(b[k][i]) > int(a[k][i])
        "->",
        "steps in sum",
        "| rise on",
        (
        (r[0], r[1]): r
        ),
        except OSError:
        for r in (l.rstrip("\n").split("\t") for l in open(p, encoding="utf8"))
        len(up),
        name,
        reverse=True,
        sum(int(a[k][i]) for k in both),
        sum(int(b[k][i]) for k in both),
        try:
        up[:6],
    "admitted by both",
    "declarations in both",
    "LOST (finished texts)", len(lost_fin), [(short(k), b[k][3]) for k in lost_fin][:25]
    "PANIC or no report, new",
    "refusals whose kinds moved",
    "sketches that no longer stand",
    "| body hash moved",
    "| gone",
    "| only after",
    "| only before",
    )
    )
    [k for k in lost if not sketch(k[0])],
    [k for k in lost if sketch(k[0])],
    [short(k) for k in hashes][:12],
    [short(k) for k in lost_sk][:12],
    Counter((a[k][3], b[k][3]) for k in kinds).most_common(10),
    Counter(b[k][3] for k in lost_sk).most_common(8),
    if f not in _sk:
    len(a) - len(ks),
    len(b) - len(ks),
    len(both),
    len(hashes),
    len(kinds),
    len(ks),
    len(lost_sk),
    len(pa - pb),
    len(pb - pa),
    print(
    return "/".join(k[0].split("/")[-2:]).replace(".antt", "") + ":" + k[1]
    return _sk[f]
    return {
    sorted("/".join(f.split("/")[-2:]) for f in pb - pa)[:15],
    up = sorted(
    {r[0] for r in a.values() if r[7] or r[1] == "-"},
    {r[0] for r in b.values() if r[7] or r[1] == "-"},
    }
  LOST      a declaration of a text with no hole that BEFORE admits and AFTER does not;
  PANIC     a text on which AFTER prints a panic, or gives no report, and BEFORE did not.
"""compare.py BEFORE.tsv AFTER.tsv   (two tables of table.py, over the same texts)
# (The report's statuses: admitted, has-holes, unsolved, rejected, skipped. A sketch that leaves a blank unsolved beside its hole keeps 'has-holes', and antt exits 1 on it:
# Copyright 2026 Anthropic PBC
# it does not stand.)
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
)
)
)
)
)
)
_sk = {}
a, b = load(sys.argv[1]), load(sys.argv[2])
both = [k for k in ks if stands(a[k]) and stands(b[k])]
Counted, and no bar: declarations gained; sketches (texts with a hole) that stood and no longer stand; refusals whose kinds moved; admitted declarations whose body's hash
def load(p):
def short(k):
def sketch(f):
for name, i in (("elaboration", 4), ("kernel", 5)):
from collections import Counter
gained = [k for k in ks if not stands(a[k]) and stands(b[k])]
hashes = [k for k in both if a[k][6] != b[k][6]]
Holds AFTER to BEFORE, declaration by declaration, and prints by class what moved. Exit status 1 if a BAR is broken:
import sys
kinds = [k for k in ks if not stands(a[k]) and not stands(b[k]) and a[k][3] != b[k][3]]
ks = [k for k in a if k in b]
lost = [k for k in ks if stands(a[k]) and not stands(b[k])]
lost_fin, lost_sk = (
moved; steps, in sum and the largest rises."""
pa, pb = (
print(
print(
print(
print(
print(
print(
print("gained", len(gained), Counter(a[k][3] for k in gained).most_common(8))
stands = lambda r: r[2] == "admitted" or (r[2] == "has-holes" and r[8] == "0")
sys.exit(1 if lost_fin or (pb - pa) else 0)
