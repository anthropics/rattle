















                "all": c["ALL"],
                "groups": len(G),
                "lost": len(bad),
                "n": len(res),
                "none": c["NONE"],
                "two": c["TWO"],
                (e.get("message") or e.get("text") or "")[:400],
                a, b = row(g, G[g], res)
                bad.append(d)
                c[a] += 1
                e.get("kind", ""),
                o.write("%s %s %s\n" % (g, a, b))
                x["status"],
            "%-6s n %6d groups %5d all %5d none %5d two %4d lost %d"
            "%s=%s" % (s, "ok" if r[0] == "admitted" else (r[1] or r[0])) for s, r in v
            "SUM",
            % (s, len(res), len(G), c["ALL"], c["NONE"], c["TWO"], len(bad))
            )
            continue
            continue
            e = (x.get("errors") or [{}])[0]
            for g in sorted(G):
            G[k.rsplit("-", 1)[0]].append(k)
            if s + "/" + d not in ke or not os.path.exists(f):
            n = x["name"].split(".")[-1]
            res[d + "/" + n] = (
            tot["all"],
            tot["groups"],
            tot["lost"],
            tot["n"],
            tot["none"],
            tot["two"],
            {
            }
        "%-6s n %6d groups %5d all %5d none %5d two %4d lost %d"
        % (
        )
        )
        )
        )
        c = collections.Counter()
        f = os.path.join(R, d, label + ".json")
        for x in j["declarations"]:
        from .sets import SETS
        from sets import SETS
        G = groups(res)
        if "-" in n and n.startswith("g"):
        if j is None:
        if not os.path.isdir(os.path.join(R, d)):
        j = json.load(open(f))
        j = read_report(f)
        n = k.split("/")[-1]
        print(
        res, bad = load(root, s, label)
        return "ALL", ""
        return "TWO", " ".join(
        return None
        tot.update(
        with open(os.path.join(root, "verdicts-%s-%s.txt" % (s, label)), "w") as o:
    """The report at f, or None if it is missing, does not parse, or holds no declarations, or stopped."""
    """{folder/gNAME: [folder/gNAME-spelling, ...]}, groups of two or more, members in the report's order."""
    """{folder/name: (status, kind, message)} and the list of folders lost."""
    )
    except Exception:
    except ImportError:  # run by its path
    f = os.path.join(sys.argv[1], "known-empty.txt")
    for d in sorted(os.listdir(R)):
    for k in res:
    for s in sets:
    G = collections.defaultdict(list)
    if len(st) > 1:
    if st == {"admitted"}:
    ke = known_empty()
    print(
    R = os.path.join(root, s)
    res, bad = {}, []
    return "NONE", "/".join(sorted(set(r[1] or r[0] for s, r in v)))
    return j if j.get("declarations") and not j.get("stopped") else None
    return res, bad
    return set(open(f).read().split()) if os.path.exists(f) else set()
    return {g: v for g, v in G.items() if len(v) > 1}
    root, label = sys.argv[1:3]
    sets = sys.argv[3:] or SETS
    st = set(x[1][0] for x in v)
    tot = collections.Counter()
    try:
    try:
    v = [(k.rsplit("-", 1)[1], res[k]) for k in ks]
"""
"""verdicts.py ROOT LABEL [SET ...]: one row a group; counts by set.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
A group is a declaration at several spellings that convert: names gNAME-spelling in one folder's text, the
def groups(res):
def known_empty():
def load(root, s, label):
def read_report(f):
def row(g, ks, res):
if __name__ == "__main__":
import collections
import json
import os
import sys
Rows go to ROOT/verdicts-SET-LABEL.txt; the printed line of a set is: n (declarations), groups, all, none, two, and lost (folders with no usable report).
spelling being what stands after the last '-'. A row: folder/gNAME, then ALL, NONE kind/kind, or TWO spelling=verdict ...
The old kit's 'two' is this 'two' (a group with more than one status). A report is LOST if it is missing, does not parse, or holds no declarations or a stop,
unless known-empty.txt names the folder: those texts (mutated fixtures, one generated folder) are refused whole by trunk too, and stand there by name.
