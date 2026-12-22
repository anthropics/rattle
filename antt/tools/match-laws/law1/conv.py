











                            "%s=%s:%s" % (k, v, w.replace(" ", "_"))
                            for k, v, w in rows[g][1]
                        " ".join(
                        ),
                        g,
                        rows[g][0],
                    "%s %s %s\n"
                    "lawq refused otherwise than by the types: " + (q[1] or q[0]),
                    "UNDECIDED",
                    % (
                    )
                " ".join(r.get(p["e"], ("", "", ""))[2].split())[:160]
                "DIFFER"
                "LOST",
                "text"
                (p["g"], p["first"], p["k"], "NOT ASKED", p["why"], "", 0, "", "")
                )
                )  # else a limit at lawq would move a LETTER pair to OPEN unseen
                and not p.get("sameb", True)
                and p.get("sameb", True)
                and p.get("textb", True)
                and p["regime"]
                and p["text"]
                and q[0] != "admitted"
                and q[1] != "TypeMismatch"
                c["CONVERT"],
                c["DIFFER"],
                c["LOST"],
                c["NOT ASKED"],
                c["UNDECIDED"],
                c["VOID"],
                else ""
                else "CONVERT"
                else "CONVERT*"
                else "gamma"
                else "LOST"
                else "NOT ASKED"
                else "open"
                else "regime"
                else "UNDECIDED"
                else "VOID"
                else ("letter" if p.get("textb", True) else "text")
                gd,
                if "CONVERT" in vs
                if "DIFFER" in vs
                if "LOST" in vs
                if "UNDECIDED" in vs
                if "VOID" in vs
                if not p["regime"]
                if not p["text"]
                if p.get("ownsame")
                if p.get("sameb", True) and q[0] == "admitted"
                if r and v == "DIFFER"
                if vs == {"CONVERT"}
                kinds[p["kind"]] += 1
                o.write(
                o.write("\t".join(str(x) for x in p) + "\n")
                s,
                v in ("CONVERT", "DIFFER")
                v, w = (
                what + " refused in the sister text, admitted in the first half",
                why[v + ": " + w] += 1
            "%-6s pairs convert %6d differ %5d undecided %4d void %5d notasked %5d lost %4d groups differ %4d"
            "SUM",
            # LETTER: one text (binders' names in the bodies too), same regime, the same binders, whole types convert (lawq). GAMMA: the same but that one member has module parameters which the other lacks, own binders alike:
            # to the letter after weakening Γ. OPEN: the members' OWN binders differ: two texts at two types, and 1.5's first bullet: NO LAW; it measures what is bound again.
            % (
            (e.get("message") or e.get("text") or ""),
            )
            )
            )
            )
            )
            )
            ):
            c["files lost"] += 1
            c["NOT ASKED"] += 1
            c[v + " " + cls] += 1
            c[v] += 1
            cls = (
            continue
            e.get("kind", ""),
            for g in sorted(rows):
            for p in prs:
            g = p["g"]
            if (
            if v == "DIFFER":
            if v in ("VOID", "UNDECIDED", "LOST"):
            msg = (
            per[g].append((p["k"], v, w))
            per[p["g"]].append((p["k"], "NOT ASKED", p["why"]))
            prs.append(
            prs.append((g, p["first"], p["k"], v, w, p["kind"], p["size"], cls, msg))
            q = r.get(p["q"], ("?", "")) if r else ("?", "")
            return "LOST", "a line is missing from the report"
            return "VOID", "control against the copy refused: " + (v[1] or v[0])
            return "VOID", "copy of a member not admitted: " + r.get(h, ("?", "?"))[1]
            return (
            rows[g] = (st, [x for x in v if x[1] != "CONVERT"])
            st = (
            tot["CONVERT"],
            tot["DIFFER"],
            tot["gd"],
            tot["LOST"],
            tot["NOT ASKED"],
            tot["UNDECIDED"],
            tot["VOID"],
            v, w = judge(p, r)
            vs = set(x[1] for x in v)
            why["not asked: " + p["why"]] += 1
            x["status"],
        "%-6s pairs convert %6d differ %5d undecided %4d void %5d notasked %5d lost %4d groups differ %4d"
        % (
        )
        )
        )
        c, why, kinds, rows, prs = tally(root, s, label)
        c["LOST"] += 1
        e = (x.get("errors") or [{}])[0]
        f = os.path.join(R, d)
        for g, v in per.items():
        for p in ix["notasked"]:
        for p in ix["pairs"]:
        gd = sum(1 for v in rows.values() if v[0] == "DIFFER")
        if not os.path.isdir(f):
        if p[n] not in r:
        if r is None:
        if r.get(h, ("?",))[0] != "admitted":
        if r[name][0] != "admitted":
        if v[0] != "admitted":
        ix = json.load(open(os.path.join(f, "law-index.json")))
        per = collections.defaultdict(list)
        print(
        print("   %6d %s" % (v, k))
        r = report(f, label)
        r[x["name"].split(".")[-1]] = (
        return "CONVERT", ""
        return "DIFFER", v[1]
        return "LOST", "no usable report"
        return "VOID", "the question is not well typed: " + (v[1] or v[0])
        return None
        tot.update(c)
        tot["gd"] += gd
        v = r.get(c, ("?", "missing"))
        wh.update(why)
        why["no sister set"] += 1
        with open(os.path.join(root, "conv-%s-%s.txt" % (s, label)), "w") as o:
        with open(os.path.join(root, "pairs-%s-%s.tsv" % (s, label)), "w") as o:
    """(verdict, detail) of one pair, against the folder's report r."""
    )
    c = collections.Counter()
    for c in (p["c1"], p["ck"]):
    for d in sorted(os.listdir(R)) if os.path.isdir(R) else []:
    for h, what in ((p["h1"], "copy"), (p["hk"], "copy")):
    for k, v in wh.most_common(14):
    for n in ("first", "k", "h1", "hk", "c1", "ck", "s", "e", "q"):
    for name, what in ((p["first"], "first member"), (p["k"], "member")):
    for s in sets:
    for x in j["declarations"]:
    from .sets import SETS
    from .verdicts import read_report
    from sets import SETS
    from verdicts import read_report
    if j is None:
    if not os.path.isdir(R):
    if r is None:
    if v[0] != "admitted":
    if v[0] == "admitted":
    if v[0] == "rejected" and v[1] == "TypeMismatch":
    if write:
    j = read_report(os.path.join(d, label + ".json"))
    kinds = collections.Counter()
    print(
    prs = []
    R = os.path.join(root, "%s.conv.%s" % (s, label))
    r = {}
    return "UNDECIDED", v[1] or v[0]
    return c, why, kinds, rows, prs
    return r
    root, label = sys.argv[1:3]
    rows = {}
    sets = sys.argv[3:] or SETS
    tot = collections.Counter()
    v = r.get(p["e"], ("?", "missing"))
    v = r.get(p["s"], ("?", "missing"))
    wh = collections.Counter()
    why = collections.Counter()
  CONVERT    the question was admitted;
  DIFFER     it was refused as a TypeMismatch and all its controls were admitted;
  LOST       the folder has no usable report, or a line is missing from it, or a member admitted in the first half is refused here: nothing can be said.
  NOT ASKED  mkconv could not write it (by reason);
  UNDECIDED  it was refused for another reason (a step limit, say), by kind: the terms were not compared;
  VOID       a control failed (a member against its copy, or the question itself not well typed): not a failure of the law;
"""
"""conv.py ROOT LABEL [SET ...]: the second half of Law 1, one row a group; counts by set.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
A group takes DIFFER if any pair differs; else LOST, UNDECIDED if any is; CONVERT if all convert; CONVERT* if some do and the rest are void or not asked; else VOID; else NOT ASKED.
A pair has a class. LETTER: one text, read with the same definitions unfolded, at the same number of binders, whole types converting as they stand (lawq): Law 1 to the letter.
def judge(p, r):
def report(d, label):
def tally(root, s, label, write=True):
except ImportError:  # run by its path
GAMMA: the same, but that one member stands under module parameters which the other lacks (own binders alike): to the letter after weakening Γ.
if __name__ == "__main__":
import collections
import json
import os
import sys
OPEN: one text, but the two members' OWN binders differ; asked at the union of both. NO LAW REACHES IT (A ≢ A′, the clause heads differ in arity, and 1.5's first bullet): it measures what trunk binds again by dependence.
Reads SET.conv.LABEL: law-index.json and the report LABEL.json. A pair is
REGIME: one text, read with different definitions unfolded. TEXT: two different bodies (a clause against an elim, say): the group's name joins them, not the law.
Rows go to ROOT/conv-SET-LABEL.txt, pairs to ROOT/pairs-SET-LABEL.tsv (g, first, k, verdict, why, kind of match, size, class, error's first 160 characters).
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
