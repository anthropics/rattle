#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# sieve_count.py WORK OUTDIR : the sieve's count. Writes OUTDIR/z-out.txt.
import collections
import json
import os
import sys

ROOT = sys.argv[2].rstrip("/") + "/"
R = ROOT + "z/"
meta = json.load(open(ROOT + "z-meta.json"))
H = sys.argv[1].rstrip("/") + "/old/"
M = {m["fid"]: m for m in json.load(open(H + "meta.json"))}
V = {}
bad = 0
pan = 0
for d in sorted(os.listdir(R)):
    p = R + d + "/z.json"
    if not os.path.isfile(p):
        continue
    try:
        j = json.load(open(p))
    except Exception:
        bad += 1
        continue
    if not j.get("declarations"):
        bad += 1
        continue
    if "panicked" in open(R + d + "/z.err", errors="replace").read():
        pan += 1
    for x in j["declarations"]:
        e = (x.get("errors") or [{}])[0]
        V[x["name"].split(".")[-1]] = (
            x["status"],
            e.get("kind", ""),
            (e.get("message") or e.get("text") or "")[:600],
        )
c = collections.Counter()
o = open(ROOT + "z-out.txt", "w")
print("files bad", bad, "panics", pan, "decls", len(V), file=o)
ex = collections.defaultdict(list)
cc = collections.Counter()
for tag, fid, lab, k, v in meta:
    y = V.get("y" + tag, ("missing", "missing"))
    z = V.get("z" + tag, ("missing", "missing", ""))
    m = M[fid]
    sig = [p for p in m["parts"][1:] if p["label"] == lab][0]["sub"][2]
    mirror = sig == "ℕ"
    g = "g%d-%s" % (fid, lab)
    gadm = V.get(g, ("missing",))[0]
    key = ("plain ℕ" if mirror else "exception",)
    if gadm != "admitted":
        c[key + ("instance not admitted here",)] += 1
        continue
    e = V.get("e%d-%s" % (fid, lab), ("missing",))[0]
    c[key + ("open question e: " + e,)] += 1
    if y[0] != "admitted":
