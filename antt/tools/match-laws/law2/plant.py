#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# plant.py SRC LABEL DST : CAN THE INSTRUMENT SEE A FAILURE? One folder of SRC (a set that LABEL has run and sort.py sorted) is copied to DST with LABEL's reports as label 'clean';
# then three faults are planted in DST's texts, each in a family of its own that was clean: (1) an instance's body is changed in set e, in the instance and in its copy: TERM must fail, the controls pass;
# (2) an instance's body is made ill-typed in set v: VERDICT must fail; (3) a witness of σ is made ill-typed in set v: the instance must be VOID. plant.sh then runs label 'planted' and holds the two against each other.
import json
import os
import re
import shutil
import sys

SRC, L, DST = sys.argv[1:4]
meta = json.load(open(SRC + "/meta.json"))
fam = {
    l.split("\t")[0]: l.rstrip("\n").split("\t")
    for l in open("%s/fam-%s.tsv" % (SRC, L))
}
good = (
    lambda m: fam[str(m["fid"])][3:6] == ["admitted", "-", "-"]
    and m["form"][0] == "c"
    and " = zero" in m["decl"]
    and len(m["parts"]) > 1
    and m["parts"][1]["sub"][3] == "t"
    and m["parts"][1]["sub"][0] not in ("oi", "oj", "oφ")
)
import collections

cnt = collections.Counter(m["folder"] for m in meta if good(m))
folder = sorted(f for f, n in cnt.items() if n >= 3)[
    0
]  # the first folder with three clean families by clauses
M = [m for m in meta if m["folder"] == folder]
shutil.rmtree(DST, ignore_errors=True)
for k in "ve":
    os.makedirs("%s/%s/%s" % (DST, k, folder))
    for a, b in (
        ("Lib.antt", "Lib.antt"),
