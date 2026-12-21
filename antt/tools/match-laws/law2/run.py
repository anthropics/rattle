






                    "-c",
                    "bash",
                    "ulimit -v 12000000; exec nice -n 19 timeout 900 %s report --no-cache Lib.antt"
                    % B,
                [
                ],
                cwd=d,
                env=env,
                stderr=e,
                stdout=o,
            ).returncode
            rc = str(ex)
            rc = subprocess.run(
        c[rc] += 1
        except Exception as ex:
        mx = max(mx, t)
        open(os.path.join(d, label + ".err"), "w") as e,
        open(os.path.join(d, label + ".json"), "w") as o,
        try:
    "".join(sha(os.path.join(d, "Lib.antt")) for d in dirs).encode()
    "exit codes",
    "folders",
    "program %s %s\nvariables %s\ntexts %s\n"
    "run",
    "wall %.0fs longest %.0fs" % (time.time() - T, mx),
    % (B, sha(B), " ".join(sys.argv[4:]) or "(none)", texts)
    ):
    dict(c),
    for d in sorted(os.listdir(R))
    for rc, t in ex.map(one, dirs):
    if os.path.isdir(os.path.join(R, d))
    label,
    len(dirs),
    os.path.join(R, d)
    R,
    return rc, time.time() - t
    t = time.time()
    with (
# A WAY OF RUNNING antt is the program and the variables. 16 at a time, each under nice 19, ulimit -v 12 GB, timeout 900 s.
# Copyright 2026 Anthropic PBC
# run.py DIR LABEL BIN [VAR=VAL ...] : 'antt report --no-cache Lib.antt' in every folder under DIR (a set: OUT/v or OUT/e), LABEL.json and LABEL.err beside each text.
# SPDX-License-Identifier: Apache-2.0
# THE WAY IS WRITTEN DOWN beside the set, so that cmp2.py can say which two ways it compares, and refuse two sets of texts that differ
#!/usr/bin/env python3
)
)
).hexdigest()[:16]
]
c = collections.Counter()
def one(d):
dirs = [
env = dict(os.environ)
env.update(a.split("=", 1) for a in sys.argv[4:])
import collections
import concurrent.futures as cf
import hashlib
import os
import subprocess
import sys
import time
mx = 0
open(os.path.join(R, "way-%s.txt" % label), "w").write(
print(
R, label, B = sys.argv[1:4]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
T = time.time()
texts = hashlib.sha256(
with cf.ThreadPoolExecutor(int(os.environ.get("RJ", "16"))) as ex:
