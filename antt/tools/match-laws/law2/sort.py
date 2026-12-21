









                        f.get("prefix", ""),
                        f["fam"],
                        f["fill"],
                        f["form"],
                        f["goal"],
                        f["s"],
                    ",".join(sorted(ft[f["fid"]])) or "-",
                    ",".join(sorted(fv[f["fid"]])) or "-",
                    "VERDICT",
                    % (
                    (x[7], x[8]) for x in rs
                    ),
                    b[0] + ("/" + b[1] if b[1] else ""),
                    f.get("name")
                    f.get("prefix", ""),
                    f["fam"],
                    f["fill"],
                    f["form"],
                    f["gap"],
                    f["goal"],
                    f["s"],
                    fid,
                    form(f),
                    form(f),
                    g,
                    kind,
                    lab,
                    msg,
                    open("%s/%s/way-%s.txt" % (OUT, k, L)).read().split("\n")[:3]
                    or "%s%s:%s:%s:%s%s"
                    p["sub"][0],
                    p["sub"][2],
                    s,
                    str(f["fid"]),
                "   %-8s %-10s %7d (%d)" % (h, s, C[h + " " + s], len(famhit[(h, s)]))
                " | ".join(
                "%s %d" % kv for kv in sorted(br.items(), key=lambda kv: -kv[1])[:7]
                "%s:=%s %d" % (a, b, n)
                "TERM not asked: a control fails (%s)"
                "TERM",
                % (
                % (E.get(c, ("", "missing"))[1] or E.get(q, ("", "missing"))[1])
                (
                (e.get("message") or e.get("text") or "")[:160]
                )
                ),
                ),
                ).most_common(6)
                + [str(per[f["fid"]][k]) for k in ("adm", "void", "asked", "unasked")]
                .replace("\n", " ")
                .replace("\t", " "),
                [
                ]
                by[(g, fm)]["bases"],
                e.get("kind", ""),
                f.get("name")
                famhit[(h, s, g)]  # noqa: B023
                fid,
                fm,
                for (a, b), n in collections.Counter(
                for s in ("X14-face", "X14-call", "X14-later", "X14-plain")
                form(f),
                g,
                k,
                kind,
                lab,
                len(famhit[("TERM", "BUG", g, fm)]),
                len(famhit[("VERDICT", "BUG", g, fm)]),
                msg,
                or "%s%s:%s:%s:%s%s"
                p["sub"][0],
                p["sub"][2],
                s,
                x["status"],
            "          bases refused: "
            "   the way, set %s: %s"
            "%s verdict %d, term %d of %d"
            ", ".join(
            "\t".join(
            "BUG" if verdict and t["x14"] == "plain" else "X14-" + t["x14"]
            % (
            % (
            (
            )
            )
            )
            )
            )
            )
            )
            )
            ),
            *[
            *k,
            + ", ".join(
            + "\n"
            24
            ]
            ] += 1
            bad += 1
            bad += 1
            by[g]["admitted"],
            by[g]["bases"],
            by[g]["families"],
            by[g]["instances"],
            by[g]["term not asked"] += 1
            by[g]["terms asked"],
            by[g]["VERDICT " + s] += 1
            by[g]["void"] += 1
            C[
            C["instance: 'abbrev' moves the verdict"] += 1
            C["TERM not asked: a side is not admitted as abbrev"] += 1
            C["TERM not decided: the question is refused with kind %s" % kind] += 1
            C["terms convert"] += 1
            C["VERDICT " + s] += 1
            C["void"] += 1
            continue
            continue
            continue
            continue
            continue
            continue
            continue  # a file that does not parse gives a report with no declaration: it is LOST, as a missing report is
            continue  # a limit, say: no word on the terms
            continue  # run.py's way-LABEL.txt lies beside the folders
            e = (x.get("errors") or [{}])[0]
            fails.append(
            famhit[("VERDICT", s)].add(fid)
            famhit[("VERDICT", s, g)].add(fid)
            famhit[("VERDICT", s, g, form(f))].add(fid)
            for fm in ("clauses", "local", "tail")
            g,
            j = json.load(open(os.path.join(R, d, L + ".json")))
            len(famhit[("TERM", "BUG", g)]),
            len(famhit[("VERDICT", "BUG", g)]),
            len(rs),
            len({x[4] for x in rs}),
            P.append(
            pan += 1
            per[fid]["unasked"] += 1
            per[fid]["unasked"] += 1
            per[fid]["unasked"] += 1
            per[fid]["void"] += 1
            s = sort_of(f, p, kind, True)
            st, kind, msg = V.get(n, ("missing", "missing", ""))
            V[x["name"].split(".")[-1]] = (
            x("TERM"),
            x("VERDICT"),
        "          by form, BUG families of bases: "
        "   %-6s %6d / %6d / %7d / %7d / %7d | %5d, %5d | %4d, %4d"
        "   at %s := %s (family %d, %s): %s" % (r[7], r[8], r[4], r[5], r[10][:150])
        "%s/%s/%s %d" % (*k, v)
        "-- %s %s %s %s %s: %d, %d; by what is put: %s"
        "BIDIR",
        "BODY",
        "BUG",
        "K3",
        "NO SCORE: %d files of set v and %d of set e gave no report or an empty one: what follows counts only what was seen"
        "NOLAW",
        "X14-call",
        "X14-face",
        "X14-later",
        "X14-plain",
        % (
        % (
        % (badv, bade)
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )  # 1.4 lets a VERDICT fall in its three places only
        + "; ".join(
        b = V.get("g%d-b" % f["fid"], ("missing", "missing"))
        by[g]["  base refused: " + V.get(b, ("missing", "missing"))[1]] += 1
        by[g]["admitted"] += 1
        by[g]["base refused"] += 1
        by[g]["instances"] += 1
        by[g]["TERM " + s] += 1
        by[g]["terms asked"] += 1
        C["admitted"] += 1
        C["base refused"] += 1
        C["base: 'abbrev' moves the verdict"] += 1
        C["bases"],
        C["instances"] += 1
        C["TERM " + s] += 1
        C["terms asked"] += 1
        continue
        e, c, q = ("%s%d-%s" % (k, fid, lab) for k in "ecq")
        except Exception:
        fails.append(
        famhit[("TERM", s)].add(fid)
        famhit[("TERM", s, g)].add(fid)
        famhit[("TERM", s, g, form(f))].add(fid)
        for k, v in collections.Counter((r[0], r[1], r[9]) for r in fails).most_common(
        for x in j["declarations"]:
        if "panicked" in open(os.path.join(R, d, L + ".err"), errors="replace").read():
        if (w in V and not ok(V, w)) or (x in V and not ok(V, x)):
        if C[h + " " + s]:
        if not (ok(E, b) and ok(E, n)):
        if not (ok(E, c) and ok(E, q)):
        if not j.get("declarations"):
        if not ok(E, e) and kind != "TypeMismatch":
        if not ok(V, n):
        if not os.path.isdir(os.path.join(R, d)):
        if ok(E, e):
        if ok(E, n) != True:
        lab = p["label"]
        len(anyb - famhit[("VERDICT", "BUG")]),
        len(anyb),
        len(famhit[("VERDICT", "BUG")]),
        n = "g%d-%s" % (fid, lab)
        o.write(
        o.write("\t".join(str(x) for x in r) + "\n")
        P.append(
        P.append(
        P.append("   %s: %d" % (k, C[k]))
        P.append("   the way, set %s: not recorded" % k)
        per[fid]["adm"] += 1
        per[fid]["asked"] += 1
        return "BIDIR"
        return "BODY"
        return "K3"  # NO FAMILY HAS THIS TAG TODAY: every hcom of the grids (fills M, L) spells only Γ, which no step removes, so no witness is wanted and THE LAW IS OWED
        return "NOLAW"
        return (
        s = sort_of(f, p, "")
        set().union(
        st, kind, msg = E.get(e, ("missing", "missing", ""))
        try:
        w = "w%d-%s" % (fid, lab)
        x = "x%d-%s" % (fid, lab)
    "   (of them %d have a formal hcom over Γ in the matched type: in the score: no witness is wanted there)"
    "admitted",
    "antt's KINDS at the failures: "
    "base refused",
    "bases",
    "BlankNotDetermined",
    "BY GAP: families / bases / instances / admitted / terms asked | families with a BUG: verdict, term | within the exception: verdict, term"
    "CannotInfer",
    "families",
    "instances",
    "LAW 2, way %s, set %s: files without a report: v %d, e %d; files with a panic: v %d, e %d"
    "terms asked",
    "terms convert",
    "THE SCORE: of %d admitted bases, %d fail the law outside every exception (BUG): %d by a verdict, %d by a term alone"
    "THE SHORTEST TEXT OF EACH KIND OF FAILURE (half, sort, gap, form, antt's kind: instances, families):"
    "Undetermined",
    "UndeterminedImplicit",
    "Unsolved",
    "UnsolvedMeta",
    "void",
    % (
    % (L, OUT, badv, bade, panv, pane)
    % len(anyb & hc)
    (fv if r[0] == "VERDICT" else ft)[r[4]].add(r[1])
    )
    )
    )
    )
    )
    )
    )
    )
    ):
    + ", ".join(
    b = "g%d-b" % fid
    bad = 0
    br = {k.strip()[14:]: v for k, v in by[g].items() if k.startswith("  base refused")}
    by[(g, form(f))]["bases"] += 1
    by[g]["bases"] += 1
    by[g]["families"] += 1
    C["bases"] += 1
    C["families"] += 1
    collections.Counter
    except Exception:
    fid = f["fid"]
    for d in sorted(os.listdir(R)):
    for f in meta:
    for p in f["parts"][1:]:
    for r in fails:
    for s in (
    g = f["gap"]
    grp.items(), key=lambda kv: (kv[0][1] != "BUG", kv[0][0], -len(kv[1]))
    grp[(r[0], r[1], r[2], r[3], r[9])].append(r)
    if br:
    if f["blank"] and kind in META_KINDS:
    if k.startswith(("TERM not", "base:", "instance:")):
    if not ok(V, b):
    if ok(V, b) != ok(E, b):
    if t.get("k3"):
    if t.get("nolaw"):
    if t.get("x14"):
    if way == "t" and kind == "CannotInfer":
    P.append(
    P.append(
    P.append(
    P.append(
    P.append(
    P.append("   " + D[r[4]]["decl"].replace("@", "g").replace("\n", "\n   "))
    P.append("%-16s %7d" % (k, C[k]))
    pan = 0
    r = min(rs, key=lambda r: (len(D[r[4]]["decl"]), len(r[8])))
    R = os.path.join(OUT, k)
    return "BUG"
    return V, bad, pan
    t = p["tag"]
    try:
    V = {}
    way = p["sub"][3]
    x = lambda h: len(
#   BIDIR     by text only, kind CannotInfer: the bidirectional rules' refusal of a term put by text; outside the law (1.3)
#   BODY      a body with a blank, refused with a kind of the metavariable unifier's (1.5)
#   BUG       none of these: the law fails
#   K3        beneath a formal hcom, box, cap, V, vin, vproj WHERE A WITNESS IS WANTED (it spells a variable that a step removes): not claimed until the witness has those arms (1.3). No family is so tagged today: an hcom over Γ alone is no excuse
#   NOLAW     section 1.5: σ makes a face of Γ false
#   TERM     'the instance ≡ the base at σ' by rfl0 at open arguments      (set e; asked only where both are admitted there and both controls pass, else NOT ASKED, by reason)
#   VERDICT  is the instance admitted?                                     (set v)
#   X14-face / X14-call / X14-later / X14-plain    the exception of 1.4: σ gives an equation's type one element or makes it a record; the place that the family was built for. A VERDICT under 'plain' is a BUG.
# Copyright 2026 Anthropic PBC
# Each failure is SORTED, by the generator's tags and antt's error kind, first that applies:
# For every family whose BASE is admitted, and every instance whose witness of σ is admitted (else VOID):
# one row a family, for cmp2.py
# sort.py OUT LABEL [show] : LAW 2's SCORE for one way of running antt (LABEL: what run.py wrote in OUT/v and OUT/e). Writes OUT/score-LABEL.txt (printed too) and OUT/fails-LABEL.tsv (a row a failure).
# SPDX-License-Identifier: Apache-2.0
# the shortest family of each kind of failure, with its text
#!/usr/bin/env python3
)
)
)
)
)
)
)  # by family: instances admitted, void, terms asked, terms not asked
):
]:
anyb = famhit[("VERDICT", "BUG")] | famhit[("TERM", "BUG")]
by = collections.defaultdict(collections.Counter)
C = collections.Counter()
D = {f["fid"]: f for f in meta}
def load(k):
def sort_of(f, p, kind, verdict=False):
E, bade, pane = load("e")
ex = {}
fails = []
famhit = collections.defaultdict(set)
for f in meta:
for g in [g for g in by if isinstance(g, str)]:
for h in ("VERDICT", "TERM"):
for k in "ve":
for k in [
for k in sorted(C):
for k, rs in sorted(
for r in fails:
for r in fails:
form = lambda f: {"c": "clauses", "l": "local", "t": "tail"}[f["form"][0]]
ft = collections.defaultdict(set)
fv = collections.defaultdict(set)
grp = collections.defaultdict(list)
hc = {f["fid"] for f in meta if any(c in "ML" for c in f.get("fill", ""))}
if badv or bade:
import collections
import json
import os
import sys
meta = json.load(open(OUT + "/meta.json"))
META_KINDS = {
ok = lambda T, n: T.get(n, ("missing",))[0] == "admitted"
open("%s/lost-%s.txt" % (OUT, L), "w").write("%d %d\n" % (badv, bade))
open("%s/score-%s.txt" % (OUT, L), "w").write("\n".join(P) + "\n")
OUT, L = sys.argv[1], sys.argv[2]
P = []
P.append(
P.append(
P.append(
P.append(
P.append(
P.append(
P.append("FAILURES, sorted: instances (families)")
per = collections.defaultdict(
print("\n".join(P))
show = len(sys.argv) > 3
V, badv, panv = load("v")
with open("%s/fails-%s.tsv" % (OUT, L), "w") as o:
with open("%s/fam-%s.tsv" % (OUT, L), "w") as o:
}
