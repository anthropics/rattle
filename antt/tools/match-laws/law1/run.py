#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""run.py ROOT SET[,SET...] LABEL BIN [VAR=VAL ...]: one way of running antt over one set (or several, in one pool).

A way of running antt is a binary and a list of VAR=VALUE. In each folder of ROOT/SET it runs
'BIN report --no-cache Lib.antt' and leaves LABEL.json and LABEL.err beside the text.
Prints one line a set: folders and exit codes; never a message. Largest texts first.
JOBS (default 8): 8 x 'ulimit -v 12000000' stays under 100 GB. LIMIT (default 1500): seconds for one folder.
Writes ROOT/run-LABEL.log: one line a folder, and beside each set way-LABEL.json: the program's path and sha256, the variables, a sum of the texts.
RECORD_ONLY=1 writes those and runs nothing (for reports that were run before).
"""

import collections
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT, SETS, LABEL, BIN = sys.argv[1:5]
VARS = dict(a.split("=", 1) for a in sys.argv[5:])
JOBS = int(os.environ.get("JOBS", "8"))
LIMIT = int(os.environ.get("LIMIT", "1500"))
dirs = []
for s in SETS.split(","):
    R = os.path.join(ROOT, s)
    dirs += [
        (s, os.path.join(R, d))
        for d in sorted(os.listdir(R))
        if os.path.isfile(os.path.join(R, d, "Lib.antt"))
    ]
dirs.sort(key=lambda x: -os.path.getsize(os.path.join(x[1], "Lib.antt")))


def sha(f):
    h = hashlib.sha256()
    with open(f, "rb") as o:
        for b in iter(lambda: o.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


prog = sha(BIN)
