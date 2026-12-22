



                gk[p[5]] += 1
                seen.add(p[0])
            errs[p[4]] += 1
            if p[0] not in seen:
        "%s %d / %d" % (x, cl[x + " asked"], cl[x + " differ"])
        "NO SCORE: %d lost. The figures below are what remains; they are no score."
        % tot["lost"],
        0,
        c["CONVERT letter"] + c["DIFFER letter"],
        c["CONVERT open"] + c["DIFFER open"],
        c["CONVERT"] + c["DIFFER"],
        c["DIFFER letter"],
        c["DIFFER open"],
        c["DIFFER"],
        c["LOST"] + len(bad),
        c["NOT ASKED"],
        c["UNDECIDED"],
        c["VOID"],
        cl[x + " asked"] += c["CONVERT " + x] + c["DIFFER " + x]
        cl[x + " differ"] += c["DIFFER " + x]
        for x in ("letter", "gamma", "open", "regime", "text")
        gd,
        ge2,
        if p[3] == "DIFFER":
        len(G),
        s,
        sg,
        tot[n] += x
        two,
    "asked",
    "By class, asked / differ: "
    "differ",
    "gdiff",
    "gdiff: groups with such a pair; undec: questions refused for a reason other than the terms; void: pairs whose controls failed; notask: pairs that could not be written;"
    "ge2",
    "groups",
    "groups: groups of the set; two: at two verdicts; ge2: with two or more members admitted; asked: pairs with an answer; differ: pairs that do not convert;"
    "lasked",
    "lasked, ldiffer, lgdiff: the same among LETTER pairs (one text, same unfolding, same binders, whole types convert): Law 1 to the letter. oasked, odiffer: OPEN pairs (one text, OWN binders differ): no law."
    "ldiffer",
    "lgdiff",
    "lost",
    "notask",
    "oasked",
    "odiffer",
    "set",
    "The groups that differ, by kind of match of the first member (groups, pairs):"
    "THE LAW REACHES letter (to the letter) and gamma (to the letter after weakening Γ: one member has module parameters that the other lacks). open, regime and text are OUTSIDE it: open (own binders differ) measures what is bound again by dependence."
    "two",
    "undec",
    "void",
    )
    )
    )
    + "."
    + "; ".join(
    c, w, k, rows, prs = tally(root, s, label, write=False)
    for n, x in zip(H[1:], v[1:], strict=False):
    for p in prs:
    for x in ("letter", "gamma", "open", "regime", "text"):
    from .conv import tally
    from .sets import SETS
    from .verdicts import groups, load, row
    from conv import tally
    from sets import SETS
    from verdicts import groups, load, row
    G = groups(res)
    gd = sum(1 for v in rows.values() if v[0] == "DIFFER")
    ge2 = sum(1 for g, ks in G.items() if sum(res[k][0] == "admitted" for k in ks) >= 2)
    kinds.update(k)
    lines.append(F % v)
    lines.insert(
    res, bad = load(root, s, label)
    seen = set()
    sg = len(set(p[0] for p in prs if p[3] == "DIFFER" and p[7] == "letter"))
    tot["bad"] += len(bad)
    two = sum(1 for g, ks in G.items() if row(g, ks, res)[0] == "TWO")
    v = (
    why.update(w)
"""score.py ROOT LABEL [SET ...]: writes ROOT/score-LABEL.txt: one row a set, a sum line, why pairs were void or not asked, and the groups that DIFFER by kind of match.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
)
)
)
)
)
cl = collections.Counter()
errs = collections.Counter()
except ImportError:  # run by its path
F = "%-6s %7d %5d %7d %7d %7d %6d %5d %5d %6d %5d %7d %7d %6d %7d %7d"
for s in sets:
gk = collections.Counter()
H = (
If a file or a pair is lost, its first line says NO SCORE: a lost question is neither an answer nor a cure."""
if tot["lost"]:
import collections
import os
import sys
kinds = collections.Counter()
lines += ["  %6d %6d %s" % (v, kinds[k], k) for k, v in gk.most_common()]
lines += ["  %6d %s" % (v, k) for k, v in errs.most_common()]
lines += ["  %6d %s" % (v, k) for k, v in why.most_common()]
lines = [F.replace("d", "s") % H]
lines.append(
lines.append(
lines.append(
lines.append(
lines.append(
lines.append(
lines.append("")
lines.append("")
lines.append("antt's error on the pairs that differ:")
lines.append("lost: pairs and first-half folders with no usable report.")
lines.append("Why pairs have no answer:")
lines.append(F % (("SUM",) + tuple(tot[n] for n in H[1:])))
open(os.path.join(root, "score-%s.txt" % label), "w").write("\n".join(lines) + "\n")
print(("NO SCORE (%d lost) " % tot["lost"] if tot["lost"] else "") + sumline)
root, label = sys.argv[1:3]
sets = sys.argv[3:] or SETS
sumline = lines[len(sets) + 1]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
tot = collections.Counter()
try:
why = collections.Counter()
