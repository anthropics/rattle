






            "%s/%s/%s/%s" % (SRC, k, folder, a), "%s/%s/%s/%s" % (DST, k, folder, b)
            ls[i] = l.replace(old, new)
            n += 1
        ("antt-project.json", "antt-project.json"),
        ("Lib.antt", "Lib.antt"),
        (L + ".err", "clean.err"),
        (L + ".json", "clean.json"),
        )
        if re.match(pat, l) and old in l and n < times:
        shutil.copy(
    "planted: TERM in family %d at %s; VERDICT in %d at %s; VOID in %d at %s"
    % (f1["fid"], lab(f1), f2["fid"], lab(f2), f3["fid"], lab(f3))
    ):
    0
    and " = zero" in m["decl"]
    and len(m["parts"]) > 1
    and m["form"][0] == "c"
    and m["parts"][1]["sub"][0] not in ("oi", "oj", "oφ")
    and m["parts"][1]["sub"][3] == "t"
    assert n == times, (pat, n)
    for a, b in (
    for i, l in enumerate(ls):
    for l in open("%s/fam-%s.tsv" % (SRC, L))
    l.split("\t")[0]: l.rstrip("\n").split("\t")
    lambda m: fam[str(m["fid"])][3:6] == ["admitted", "-", "-"]
    ls = open(p).read().split("\n")
    n = 0
    open("%s/%s/way-clean.txt" % (DST, k), "w").write("\n".join(w))
    open(p, "w").write("\n".join(ls))
    os.makedirs("%s/%s/%s" % (DST, k, folder))
    p = "%s/%s/%s/Lib.antt" % (DST, k, folder)
    w = open("%s/%s/way-%s.txt" % (SRC, k, L)).read().split("\n")
    w[2] = "texts (planted on purpose)"
# (2) an instance's body is made ill-typed in set v: VERDICT must fail; (3) a witness of σ is made ill-typed in set v: the instance must be VOID. plant.sh then runs label 'planted' and holds the two against each other.
# Copyright 2026 Anthropic PBC
# plant.py SRC LABEL DST : CAN THE INSTRUMENT SEE A FAILURE? One folder of SRC (a set that LABEL has run and sort.py sorted) is copied to DST with LABEL's reports as label 'clean';
# SPDX-License-Identifier: Apache-2.0
# then three faults are planted in DST's texts, each in a family of its own that was clean: (1) an instance's body is changed in set e, in the instance and in its copy: TERM must fail, the controls pass;
#!/usr/bin/env python3
)
)
]  # the first folder with three clean families by clauses
assert len(ok) >= 3, len(ok)
cnt = collections.Counter(m["folder"] for m in meta if good(m))
def edit(k, pat, old, new, times):
edit("e", r"^  g%d-%s .* = zero$" % (f1["fid"], lab(f1)), " = zero", " = suc zero", 1)
edit("e", r"^  i%d-%s .* = zero$" % (f1["fid"], lab(f1)), " = zero", " = suc zero", 1)
edit("v", r"^  g%d-%s .* = zero$" % (f2["fid"], lab(f2)), " = zero", " = record {}", 1)
edit("v", r"^  w%d-%s = " % (f3["fid"], lab(f3)), " = ", " = kI ", 1)
f1, f2, f3 = ok[0], ok[1], ok[2]
fam = {
folder = sorted(f for f, n in cnt.items() if n >= 3)[
for k in "ve":
good = (
import collections
import json
import os
import re
import shutil
import sys
json.dump(M, open(DST + "/meta.json", "w"), ensure_ascii=False)
lab = lambda f: f["parts"][1]["label"]
M = [m for m in meta if m["folder"] == folder]
meta = json.load(open(SRC + "/meta.json"))
ok = [m for m in M if good(m)]
open(DST + "/folder.txt", "w").write(folder)
print(
shutil.rmtree(DST, ignore_errors=True)
SRC, L, DST = sys.argv[1:4]
}
