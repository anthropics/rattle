#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""table.py PROG OUT.tsv DIR... [-- MORE ARGUMENTS OF 'antt report'...]

Runs 'PROG report' on every .antt under the DIRs, each alone in a scratch project, 16 at a time (JOBS=n). OUT.tsv gets a row a DECLARATION:
file, name, status, the kinds of its refusals, elaboration steps, kernel steps, the kernel's hash of its body,
'panic' where the run printed one, and how many blanks it leaves unsolved (a sketch that leaves one keeps the status
'has-holes', and antt exits 1 on it). A run that gave no report has one row, with the name '-' and its exit status. A
text with a hole is run under --allow-holes. compare.py holds two such tables together."""

import json
import os
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
try:
    from .twins import project_for
except ImportError:  # run by its path
    from twins import project_for

resource.setrlimit(resource.RLIMIT_AS, (8_000_000_000, 20_000_000_000))
argv = sys.argv[1:]
more = []
if "--" in argv:
    more = argv[argv.index("--") + 1 :]
    argv = argv[: argv.index("--")]
prog, out, roots = argv[0], argv[1], argv[2:]


def one(p):
    with tempfile.TemporaryDirectory() as s:
        raw = open(p, "rb").read()
        open(s + "/Lib.antt", "wb").write(raw)
        open(s + "/antt-project.json", "w", encoding="utf8").write(
            project_for(raw.decode("utf8", "replace"))
        )
        code = "\n".join(
            l
            for l in raw.decode("utf8", "replace").split("\n")
            if not l.lstrip().startswith("--")
        )
        cmd = (
            [
                "nice",
                "-n",
                "19",
                "prlimit",
                "--as=20000000000",
                "timeout",
                "-k",
                "5",
                "120",
                prog,
                "report",
                "--no-cache",
