#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sort.py OUT LABEL [show] : LAW 2's SCORE for one way of running antt (LABEL: what run.py wrote in OUT/v and OUT/e). Writes OUT/score-LABEL.txt (printed too) and OUT/fails-LABEL.tsv (a row a failure).
# For every family whose BASE is admitted, and every instance whose witness of σ is admitted (else VOID):
#   VERDICT  is the instance admitted?                                     (set v)
#   TERM     'the instance ≡ the base at σ' by rfl0 at open arguments      (set e; asked only where both are admitted there and both controls pass, else NOT ASKED, by reason)
# Each failure is SORTED, by the generator's tags and antt's error kind, first that applies:
#   BIDIR     by text only, kind CannotInfer: the bidirectional rules' refusal of a term put by text; outside the law (1.3)
#   NOLAW     section 1.5: σ makes a face of Γ false
#   X14-face / X14-call / X14-later / X14-plain    the exception of 1.4: σ gives an equation's type one element or makes it a record; the place that the family was built for. A VERDICT under 'plain' is a BUG.
#   K3        beneath a formal hcom, box, cap, V, vin, vproj WHERE A WITNESS IS WANTED (it spells a variable that a step removes): not claimed until the witness has those arms (1.3). No family is so tagged today: an hcom over Γ alone is no excuse
#   BODY      a body with a blank, refused with a kind of the metavariable unifier's (1.5)
#   BUG       none of these: the law fails
import collections
import json
import os
import sys

OUT, L = sys.argv[1], sys.argv[2]
show = len(sys.argv) > 3
meta = json.load(open(OUT + "/meta.json"))


def load(k):
    V = {}
    bad = 0
    pan = 0
    R = os.path.join(OUT, k)
    for d in sorted(os.listdir(R)):
        if not os.path.isdir(os.path.join(R, d)):
            continue  # run.py's way-LABEL.txt lies beside the folders
        try:
            j = json.load(open(os.path.join(R, d, L + ".json")))
        except Exception:
            bad += 1
            continue
        if not j.get("declarations"):
            bad += 1
            continue  # a file that does not parse gives a report with no declaration: it is LOST, as a missing report is
        if "panicked" in open(os.path.join(R, d, L + ".err"), errors="replace").read():
            pan += 1
        for x in j["declarations"]:
            e = (x.get("errors") or [{}])[0]
            V[x["name"].split(".")[-1]] = (
                x["status"],
                e.get("kind", ""),
                (e.get("message") or e.get("text") or "")[:160]
                .replace("\n", " ")
                .replace("\t", " "),
            )
    return V, bad, pan


V, badv, panv = load("v")
E, bade, pane = load("e")
ok = lambda T, n: T.get(n, ("missing",))[0] == "admitted"
META_KINDS = {
    "CannotInfer",
    "UnsolvedMeta",
    "Unsolved",
    "Undetermined",
    "UndeterminedImplicit",
    "BlankNotDetermined",
}


def sort_of(f, p, kind, verdict=False):
    t = p["tag"]
    way = p["sub"][3]
    if way == "t" and kind == "CannotInfer":
        return "BIDIR"
    if t.get("nolaw"):
        return "NOLAW"
    if t.get("x14"):
        return (
            "BUG" if verdict and t["x14"] == "plain" else "X14-" + t["x14"]
        )  # 1.4 lets a VERDICT fall in its three places only
    if t.get("k3"):
        return "K3"  # NO FAMILY HAS THIS TAG TODAY: every hcom of the grids (fills M, L) spells only Γ, which no step removes, so no witness is wanted and THE LAW IS OWED
    if f["blank"] and kind in META_KINDS:
        return "BODY"
    return "BUG"


C = collections.Counter()
by = collections.defaultdict(collections.Counter)
fails = []
famhit = collections.defaultdict(set)
ex = {}
form = lambda f: {"c": "clauses", "l": "local", "t": "tail"}[f["form"][0]]
per = collections.defaultdict(
    collections.Counter
)  # by family: instances admitted, void, terms asked, terms not asked
for f in meta:
    fid = f["fid"]
    g = f["gap"]
    b = "g%d-b" % fid
    C["families"] += 1
    by[g]["families"] += 1
    if not ok(V, b):
        C["base refused"] += 1
        by[g]["base refused"] += 1
        by[g]["  base refused: " + V.get(b, ("missing", "missing"))[1]] += 1
        continue
    C["bases"] += 1
    by[g]["bases"] += 1
    by[(g, form(f))]["bases"] += 1
    if ok(V, b) != ok(E, b):
        C["base: 'abbrev' moves the verdict"] += 1
    for p in f["parts"][1:]:
        lab = p["label"]
        n = "g%d-%s" % (fid, lab)
        w = "w%d-%s" % (fid, lab)
        x = "x%d-%s" % (fid, lab)
        C["instances"] += 1
        by[g]["instances"] += 1
        if (w in V and not ok(V, w)) or (x in V and not ok(V, x)):
            C["void"] += 1
            by[g]["void"] += 1
            per[fid]["void"] += 1
            continue
        if not ok(V, n):
            st, kind, msg = V.get(n, ("missing", "missing", ""))
            s = sort_of(f, p, kind, True)
            C["VERDICT " + s] += 1
            by[g]["VERDICT " + s] += 1
            famhit[("VERDICT", s)].add(fid)
            famhit[("VERDICT", s, g)].add(fid)
            famhit[("VERDICT", s, g, form(f))].add(fid)
            fails.append(
                (
                    "VERDICT",
                    s,
                    g,
                    form(f),
                    fid,
                    lab,
                    f.get("name")
                    or "%s%s:%s:%s:%s%s"
                    % (
                        f["fam"],
                        f["s"],
                        f["fill"],
                        f["goal"],
                        f["form"],
                        f.get("prefix", ""),
                    ),
                    p["sub"][0],
                    p["sub"][2],
                    kind,
                    msg,
                )
            )
            continue
        C["admitted"] += 1
        by[g]["admitted"] += 1
        per[fid]["adm"] += 1
        e, c, q = ("%s%d-%s" % (k, fid, lab) for k in "ecq")
        if ok(E, n) != True:
            C["instance: 'abbrev' moves the verdict"] += 1
        if not (ok(E, b) and ok(E, n)):
            C["TERM not asked: a side is not admitted as abbrev"] += 1
            per[fid]["unasked"] += 1
            continue
        if not (ok(E, c) and ok(E, q)):
            C[
                "TERM not asked: a control fails (%s)"
                % (E.get(c, ("", "missing"))[1] or E.get(q, ("", "missing"))[1])
            ] += 1
            by[g]["term not asked"] += 1
            per[fid]["unasked"] += 1
            continue
        st, kind, msg = E.get(e, ("missing", "missing", ""))
        if not ok(E, e) and kind != "TypeMismatch":
            C["TERM not decided: the question is refused with kind %s" % kind] += 1
            per[fid]["unasked"] += 1
            continue  # a limit, say: no word on the terms
        C["terms asked"] += 1
        by[g]["terms asked"] += 1
        per[fid]["asked"] += 1
        if ok(E, e):
            C["terms convert"] += 1
            continue
        s = sort_of(f, p, "")
        C["TERM " + s] += 1
        by[g]["TERM " + s] += 1
        famhit[("TERM", s)].add(fid)
        famhit[("TERM", s, g)].add(fid)
        famhit[("TERM", s, g, form(f))].add(fid)
        fails.append(
            (
                "TERM",
                s,
                g,
                form(f),
                fid,
                lab,
                f.get("name")
