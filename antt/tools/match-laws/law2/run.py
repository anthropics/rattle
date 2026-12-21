#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.py DIR LABEL BIN [VAR=VAL ...] : 'antt report --no-cache Lib.antt' in every folder under DIR (a set: OUT/v or OUT/e), LABEL.json and LABEL.err beside each text.
# A WAY OF RUNNING antt is the program and the variables. 16 at a time, each under nice 19, ulimit -v 12 GB, timeout 900 s.
import collections
import concurrent.futures as cf
import os
import subprocess
import sys
import time

R, label, B = sys.argv[1:4]
env = dict(os.environ)
env.update(a.split("=", 1) for a in sys.argv[4:])
dirs = [
    os.path.join(R, d)
    for d in sorted(os.listdir(R))
    if os.path.isdir(os.path.join(R, d))
]


def one(d):
    t = time.time()
    with (
        open(os.path.join(d, label + ".json"), "w") as o,
        open(os.path.join(d, label + ".err"), "w") as e,
    ):
        try:
            rc = subprocess.run(
                [
                    "bash",
                    "-c",
                    "ulimit -v 12000000; exec nice -n 19 timeout 900 %s report --no-cache Lib.antt"
                    % B,
                ],
                stdout=o,
