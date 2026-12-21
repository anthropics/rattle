#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""twinrun.py PROG OUT.tsv DIR [MORE ARGUMENTS OF 'antt check'...]

Runs PROG on every twin of DIR (twins.py's MANIFEST.tsv), each alone in a scratch project, 16 at a time (JOBS=n). OUT.tsv gets a row a
twin: twin, mode, exit, the first refusal's kind, 'panic', 'internal'. Prints counts by mode. Two
such tables, of two programs, are held together row by row."""

import os
import re
import resource
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
try:
    from .twins import project_for
except ImportError:  # run by its path
    from twins import project_for

resource.setrlimit(resource.RLIMIT_AS, (8_000_000_000, 20_000_000_000))
prog, out, d = sys.argv[1:4]
extra = sys.argv[4:]
man = [
    l.rstrip("\n").split("\t")
    for l in open(os.path.join(d, "MANIFEST.tsv"), encoding="utf8")
]
KIND = re.compile(r"^\S+?:\d+:\d+: (\w+):", re.M)


def one(r):
    with tempfile.TemporaryDirectory() as s:
        text = open(os.path.join(d, r[0]), encoding="utf8").read()
        open(s + "/Lib.antt", "w", encoding="utf8").write(text)
        open(s + "/antt-project.json", "w", encoding="utf8").write(project_for(text))
        c = (
            [
                "nice",
                "-n",
                "19",
                "prlimit",
