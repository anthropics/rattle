#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""sorttwo.py ROOT LABEL [SET ...]: the groups at two verdicts, SORTED (mktwo.py wrote the questions; antt has run). Each refused member beside the first admitted one is
  LIMIT         refused for a resource limit: cost is not invariant under conversion (1.5)
  TWO TEXTS     the two members' clauses are not one text (1.5: another text)
  NOT ONE TYPE  the identity from the one whole type to the other is refused (binders differ, or the group is one by name alone)
  K3            one text, one type, and the spellings differ ONLY beneath a formal V, hcom, box, cap, vin, vproj, at places where one of them names an OWN binder of the declaration (the nearest that a walk over text comes to
                "spells a variable that a step removes", where a witness is wanted; a part over Γ or closed terms alone is no excuse); or they differ elsewhere too, but the hybrid with the admitted member's spelling at
                those places is ADMITTED: the refusal needs them: nothing is claimed there yet (1.3)
  PLAIN         one text, one type, no such place; or the hybrid (whose type is one with the admitted member's: a control) is refused with the member's own kind: A FAILURE OF LAW 1's VERDICT HALF
  UNSETTLED     mixed, and no hybrid could be written (a mutual block), or its control fails, or it is refused with another kind, or a report is missing; UNREAD: a signature that mkconv's reader does not read
A group takes the worst of its members': PLAIN, UNSETTLED, UNREAD, K3, LIMIT, TWO TEXTS, NOT ONE TYPE. Rows: ROOT/two-LABEL.tsv (set, group, sort, member, member's sort, antt's kind, tag, the hybrid's verdict)."""

import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .conv import report
    from .sets import SETS
except ImportError:  # run by its path
    from conv import report
    from sets import SETS

ORDER = ["PLAIN", "UNSETTLED", "UNREAD", "K3", "LIMIT", "TWO TEXTS", "NOT ONE TYPE"]
root, label = sys.argv[1:3]
tot = collections.Counter()
kinds = collections.Counter()
how = collections.Counter()
rows = []
print("%-6s %6s " % ("set", "two") + " ".join("%12s" % o for o in ORDER))
for s in sys.argv[3:] or SETS:
    R = os.path.join(root, "%s.conv.%s" % (s, label))
    G = collections.defaultdict(list)
    for d in sorted(os.listdir(R)) if os.path.isdir(R) else []:
        p = os.path.join(R, d, "two-index.json")
        if not os.path.isfile(p):
            continue
        r = report(os.path.join(R, d), label) or {}
        for e in json.load(open(p)):
            st = lambda n: r.get(n, ("missing", ""))  # noqa: B023
            y = ""
            if e["kind"] == "ResourceLimit":
                v = "LIMIT"
            elif e["t"] is None:
                v = "UNREAD"
            elif not e["one"]:
