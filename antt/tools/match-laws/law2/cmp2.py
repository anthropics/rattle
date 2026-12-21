#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# cmp2.py OUT LABEL_A LABEL_B : what moves in LAW 2's score between two ways of running antt over one set (sort.py has run for both).
# By family: the base's verdict; the sorts of its failures, verdict and term; AND how many instances were admitted, void, asked and not asked: a question that is lost is a move, not a cure.
# It names the two ways (run.py wrote them down), refuses to compare over texts that differ, and warns where the two ways are one. Since refusing a base lowers a score, the scores are also given ON THE BASES THAT BOTH ADMIT.
import collections
import sys

OUT, A, B = sys.argv[1:4]
ld = lambda L: {
    l.split("\t")[0]: l.rstrip("\n").split("\t")
    for l in open("%s/fam-%s.tsv" % (OUT, L))
}
a, b = ld(A), ld(B)
way = lambda L, k: open("%s/%s/way-%s.txt" % (OUT, k, L)).read().split("\n")
bad = []
for k in "ve":
    x, y = way(A, k), way(B, k)
    print("set %s: %s: %s | %s    %s: %s | %s" % (k, A, x[0], x[1], B, y[0], y[1]))
    if x[2] != y[2]:
        bad.append("THE TEXTS OF SET %s DIFFER between the two runs" % k)
    if x[:2] == y[:2]:
        print("   NOTE: the two ways are ONE (the same program, the same variables)")
    elif x[0].split()[-1] == y[0].split()[-1]:
        print(
            "   (one program, two settings. A variable that the program does not read also gives NOTHING MOVES: hold the switch to a run that is known to differ)"
        )
for L in (A, B):
    v, e = open("%s/lost-%s.txt" % (OUT, L)).read().split()
    if v != "0" or e != "0":
        bad.append(
            "%s LOST %s files of set v and %s of set e (no report, or an empty one)"
            % (L, v, e)
        )
c = collections.Counter()
g = collections.defaultdict(collections.Counter)
adm = lambda r: r[3] == "admitted"
for k in a:
    x, y = a[k], b[k]

    def n(w):
        c[w] += 1
        g[(x[1], x[2])][w] += 1  # noqa: B023

    if x[3:] == y[3:]:
        n("the same")
        continue
    if adm(x) and not adm(y):
        n("base LOST")
    elif adm(y) and not adm(x):
        n("base GAINED")
    elif x[3] != y[3]:
        n("base refused otherwise")
    if adm(x) and adm(y):
        for col, nm in ((4, "verdict"), (5, "term")):
            for s in ("BUG", "X14", "K3", "NOLAW", "BODY", "BIDIR"):
                p, q = s in x[col], s in y[col]
                if p and not q:
                    n(
                        "%s %s %s"
                        % (
                            nm,
                            s,
                            "CURED"
                            if x[8:10] == y[8:10] or nm == "verdict"
                            else "GONE, BUT FEWER TERMS WERE ASKED",
