











            "ulimit -v 12000000; exec nice -n 19 timeout %d %s report --no-cache Lib.antt"
            % (LIMIT, BIN)
            + b" "
            + b"\n"
            + sha(os.path.join(d, "Lib.antt")).encode()
            ["bash", "-c", cmd], stdout=o, stderr=e, cwd=d, env=env
            h.update(b)
            os.path.basename(d).encode()
        (s, os.path.join(R, d))
        )
        )
        ).returncode
        cmd = (
        for b in iter(lambda: o.read(1 << 20), b""):
        for d in sorted(os.listdir(R))
        h.update(
        if os.path.isfile(os.path.join(R, d, "Lib.antt"))
        log.write("%s %s rc %s %.0fs\n" % (s, os.path.basename(d), rc, t))
        open(os.path.join(d, LABEL + ".err"), "w") as e,
        open(os.path.join(d, LABEL + ".json"), "w") as o,
        open(os.path.join(ROOT, s, "way-%s.json" % LABEL), "w"),
        rc = subprocess.run(
        rcs[s][rc] += 1
        {"bin": BIN, "sha256": prog, "vars": VARS, "texts": h.hexdigest()},
    )
    ):
    ]
    cf.ThreadPoolExecutor(JOBS) as ex,
    dirs += [
    env = dict(os.environ)
    env.update(VARS)
    for s, d, rc, t in ex.map(one, dirs):
    for t, d in sorted(x for x in dirs if x[0] == s):
    h = hashlib.sha256()
    h = hashlib.sha256()
    json.dump(
    open(os.path.join(ROOT, "run-%s.log" % LABEL), "a") as log,
    print(s, LABEL, "folders", sum(rcs[s].values()), "exit codes", dict(rcs[s]))
    R = os.path.join(ROOT, s)
    return h.hexdigest()
    return s, d, rc, time.time() - t
    s, d = x
    sys.exit(0)
    t = time.time()
    with (
    with open(f, "rb") as o:
"""
"""run.py ROOT SET[,SET...] LABEL BIN [VAR=VAL ...]: one way of running antt over one set (or several, in one pool).
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
'BIN report --no-cache Lib.antt' and leaves LABEL.json and LABEL.err beside the text.
):
A way of running antt is a binary and a list of VAR=VALUE. In each folder of ROOT/SET it runs
def one(x):
def sha(f):
dirs = []
dirs.sort(key=lambda x: -os.path.getsize(os.path.join(x[1], "Lib.antt")))
for s in SETS.split(","):
for s in SETS.split(","):
for s in SETS.split(","):
if os.environ.get("RECORD_ONLY"):
import collections
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess
import sys
import time
JOBS (default 8): 8 x 'ulimit -v 12000000' stays under 100 GB. LIMIT (default 1500): seconds for one folder.
JOBS = int(os.environ.get("JOBS", "8"))
LIMIT = int(os.environ.get("LIMIT", "1500"))
Prints one line a set: folders and exit codes; never a message. Largest texts first.
prog = sha(BIN)
rcs = collections.defaultdict(collections.Counter)
RECORD_ONLY=1 writes those and runs nothing (for reports that were run before).
ROOT, SETS, LABEL, BIN = sys.argv[1:5]
VARS = dict(a.split("=", 1) for a in sys.argv[5:])
with (
Writes ROOT/run-LABEL.log: one line a folder, and beside each set way-LABEL.json: the program's path and sha256, the variables, a sum of the texts.
