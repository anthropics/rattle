



                            "CURED"
                            else "GONE, BUT FEWER TERMS WERE ASKED",
                            if x[8:10] == y[8:10] or nm == "verdict"
                            nm,
                            s,
                        "%s %s %s"
                        % (
                        )
                    "%s/%s %d" % (*kk, vv[k]) for kk, vv in sorted(g.items()) if vv[k]
                    )
                    n(
                    n("%s %s NEW" % (nm, s))
                ", ".join(
                ),
                if p and not q:
                if q and not p:
                k,
                n("%s: %s" % (nm, "more" if int(y[col]) > int(x[col]) else "FEWER"))
                p, q = s in x[col], s in y[col]
                v,
            "   %-34s %6d   %s"
            "   (one program, two settings. A variable that the program does not read also gives NOTHING MOVES: hold the switch to a run that is known to differ)"
            "%s LOST %s files of set v and %s of set e (no report, or an empty one)"
            % (
            % (L, v, e)
            (6, "instances admitted"),
            (7, "void"),
            (8, "terms asked"),
            (9, "terms not asked"),
            )
            for s in ("BUG", "X14", "K3", "NOLAW", "BODY", "BIDIR"):
            if x[col] != y[col]:
        "NOT TO BE TRUSTED"
        )
        )
        )
        ):
        A,
        A,
        B,
        B,
        bad.append(
        bad.append("THE TEXTS OF SET %s DIFFER between the two runs" % k)
        bug(a),
        bug(b),
        c[w] += 1
        continue
        else "MOVES"
        else "NOTHING MOVES"
        for col, nm in (
        for col, nm in ((4, "verdict"), (5, "term")):
        g[(x[1], x[2])][w] += 1  # noqa: B023
        if bad
        if c["the same"] == len(a) and fa == fb
        len(both),
        n("base GAINED")
        n("base LOST")
        n("base refused otherwise")
        n("the same")
        print(
        print(
        print("   NOTE: the two ways are ONE (the same program, the same variables)")
        sum(adm(r) for r in a.values()),
        sum(adm(r) for r in b.values()),
    "bases: %s admits %d, %s %d, both %d. ON THE BASES THAT BOTH ADMIT, families with a BUG: %s %d, %s %d"
    "failures (rows): %d and %d; only in %s %d; only in %s %d"
    "LAW 2, %s: %s against %s: families %d; the same in every column %d"
    "sums: instances admitted %d and %d; void %d and %d; terms asked %d and %d; not asked %d and %d"
    "VERDICT: "
    % (
    % (len(fa), len(fb), A, len(fa - fb), B, len(fb - fa))
    % (OUT, A, B, len(a), c["the same"])
    % (S(a, 6), S(b, 6), S(a, 7), S(b, 7), S(a, 8), S(b, 8), S(a, 9), S(b, 9))
    )
    )
    + (
    def n(w):
    elif adm(y) and not adm(x):
    elif x[0].split()[-1] == y[0].split()[-1]:
    elif x[3] != y[3]:
    for l in open("%s/fam-%s.tsv" % (OUT, L))
    if adm(x) and adm(y):
    if adm(x) and not adm(y):
    if k != "the same":
    if v != "0" or e != "0":
    if x[2] != y[2]:
    if x[3:] == y[3:]:
    if x[:2] == y[:2]:
    l.split("\t")[0]: l.rstrip("\n").split("\t")
    print("NOT TO BE TRUSTED: " + m)
    print("set %s: %s: %s | %s    %s: %s | %s" % (k, A, x[0], x[1], B, y[0], y[1]))
    v, e = open("%s/lost-%s.txt" % (OUT, L)).read().split()
    x, y = a[k], b[k]
    x, y = way(A, k), way(B, k)
# By family: the base's verdict; the sorts of its failures, verdict and term; AND how many instances were admitted, void, asked and not asked: a question that is lost is a move, not a cure.
# cmp2.py OUT LABEL_A LABEL_B : what moves in LAW 2's score between two ways of running antt over one set (sort.py has run for both).
# Copyright 2026 Anthropic PBC
# It names the two ways (run.py wrote them down), refuses to compare over texts that differ, and warns where the two ways are one. Since refusing a base lowers a score, the scores are also given ON THE BASES THAT BOTH ADMIT.
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
)
)
)
a, b = ld(A), ld(B)
adm = lambda r: r[3] == "admitted"
bad = []
both = [k for k in a if adm(a[k]) and adm(b[k])]
bug = lambda d: sum(1 for k in both if "BUG" in d[k][4] or "BUG" in d[k][5])
c = collections.Counter()
fa = set(open("%s/fails-%s.tsv" % (OUT, A)))
fb = set(open("%s/fails-%s.tsv" % (OUT, B)))
for k in "ve":
for k in a:
for k, v in sorted(c.items()):
for L in (A, B):
for m in bad:
g = collections.defaultdict(collections.Counter)
import collections
import sys
ld = lambda L: {
OUT, A, B = sys.argv[1:4]
print(
print(
print(
print(
print(
S = lambda d, col: sum(int(r[col]) for r in d.values())
way = lambda L, k: open("%s/%s/way-%s.txt" % (OUT, k, L)).read().split("\n")
}
