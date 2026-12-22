



                        "mixed: the hybrid is refused with another kind than the member: UNSETTLED"
                        "mixed: the hybrid is refused with the member's own kind: PLAIN"
                        "mixed: the hybrid's type is not one with the admitted member's: UNSETTLED"
                    ] += 1
                    ] += 1
                    ] += 1
                    how[
                    how[
                    how[
                    how["mixed: the hybrid is admitted: K3"] += 1
                    v = "K3"
                    v = "PLAIN"
                    v = "UNSETTLED"
                    v = "UNSETTLED"
                "spells a variable that a step removes", where a witness is wanted; a part over Γ or closed terms alone is no excuse); or they differ elsewhere too, but the hybrid with the admitted member's spelling at
                elif st(e["y"])[0] == "admitted":
                elif st(e["y"])[1] == e["kind"]:
                else:
                if not e.get("z") or st(e["z"])[0] != "admitted":
                kinds[x[2]] += 1
                those places is ADMITTED: the refusal needs them: nothing is claimed there yet (1.3)
                v = "K3"
                v = "LIMIT"
                v = "NOT ONE TYPE" if st(e["t"])[0] == "rejected" else "UNSETTLED"
                v = "PLAIN"
                v = "TWO TEXTS"
                v = "UNREAD"
                v = "UNSETTLED"
                y = st(e["y"])[0] + ("/" + st(e["y"])[1] if st(e["y"])[1] else "")
            continue
            elif e["t"] is None:
            elif e["tag"] == "all":
            elif e["tag"] in ("none", "same"):
            elif e["y"] is None or st(e["y"])[0] == "missing":
            elif not e["one"]:
            elif st(e["t"])[0] != "admitted":
            else:
            G[e["g"]].append((v, e["r"], e["kind"], e["tag"], y))
            if e["kind"] == "ResourceLimit":
            if x[0] == "PLAIN":
            rows.append((s, g, w, x[1], x[0], x[2], x[3], x[4]))
            st = lambda n: r.get(n, ("missing", ""))  # noqa: B023
            y = ""
        c[w] += 1
        for e in json.load(open(p)):
        for x in vs:
        if not os.path.isfile(p):
        o.write("\t".join(r) + "\n")
        p = os.path.join(R, d, "two-index.json")
        r = report(os.path.join(R, d), label) or {}
        w = min((x[0] for x in vs), key=ORDER.index)
    "antt's kinds at the PLAIN members: "
    + ", ".join("%s %d" % kv for kv in kinds.most_common(10))
    c = collections.Counter()
    for d in sorted(os.listdir(R)) if os.path.isdir(R) else []:
    for g, vs in sorted(G.items()):
    for r in rows:
    from .conv import report
    from .sets import SETS
    from conv import report
    from sets import SETS
    G = collections.defaultdict(list)
    print("   %5d members %s" % (v, k))
    print("%-6s %6d " % (s, len(G)) + " ".join("%12d" % c[o] for o in ORDER))
    R = os.path.join(root, "%s.conv.%s" % (s, label))
    tot.update(c)
    tot["two"] += len(G)
  K3            one text, one type, and the spellings differ ONLY beneath a formal V, hcom, box, cap, vin, vproj, at places where one of them names an OWN binder of the declaration (the nearest that a walk over text comes to
  LIMIT         refused for a resource limit: cost is not invariant under conversion (1.5)
  NOT ONE TYPE  the identity from the one whole type to the other is refused (binders differ, or the group is one by name alone)
  PLAIN         one text, one type, no such place; or the hybrid (whose type is one with the admitted member's: a control) is refused with the member's own kind: A FAILURE OF LAW 1's VERDICT HALF
  TWO TEXTS     the two members' clauses are not one text (1.5: another text)
  UNSETTLED     mixed, and no hybrid could be written (a mutual block), or its control fails, or it is refused with another kind, or a report is missing; UNREAD: a signature that mkconv's reader does not read
"""sorttwo.py ROOT LABEL [SET ...]: the groups at two verdicts, SORTED (mktwo.py wrote the questions; antt has run). Each refused member beside the first admitted one is
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
A group takes the worst of its members': PLAIN, UNSETTLED, UNREAD, K3, LIMIT, TWO TEXTS, NOT ONE TYPE. Rows: ROOT/two-LABEL.tsv (set, group, sort, member, member's sort, antt's kind, tag, the hybrid's verdict)."""
except ImportError:  # run by its path
for k, v in how.most_common():
for s in sys.argv[3:] or SETS:
how = collections.Counter()
import collections
import json
import os
import sys
kinds = collections.Counter()
ORDER = ["PLAIN", "UNSETTLED", "UNREAD", "K3", "LIMIT", "TWO TEXTS", "NOT ONE TYPE"]
print(
print("%-6s %6d " % ("SUM", tot["two"]) + " ".join("%12d" % tot[o] for o in ORDER))
print("%-6s %6s " % ("set", "two") + " ".join("%12s" % o for o in ORDER))
root, label = sys.argv[1:3]
rows = []
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
tot = collections.Counter()
try:
with open(os.path.join(root, "two-%s.tsv" % label), "w") as o:
