#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Measure the language server analyzing many documents in one session — the one long-lived,
many-file process, where a pool of threads made once serves every analysis (docs/parallelism.md,
stage two). Opens every .core.antt file under the given roots as a
document, one after another, waiting for each one's diagnostics before opening the next (what an
editor session re-checking files looks like from the server's side), and reports the total and
per-document times. Compare runs under different CPU affinities: the server sizes its pool from
the parallelism available to the process, so `taskset -c 0` gives the single-threaded server.

    python3 bench/workload/measure_lsp.py BIN [--runs 5] [ROOT …]    (default roots: fixtures, bench)
"""

import argparse
import json
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def send(p, msg: dict) -> None:
    body = json.dumps(msg).encode()
    p.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    p.stdin.flush()


def recv(p) -> dict:
    n = None
    while True:
        line = p.stdout.readline()
        if not line:
            sys.exit("server closed its output")
        line = line.strip()
        if not line:
            break
        k, _, v = line.partition(b":")
        if k.lower() == b"content-length":
            n = int(v)
    return json.loads(p.stdout.read(n))


def session(bin_: str, files: list[Path]) -> tuple[float, list[float]]:
    p = subprocess.Popen(
        [bin_, "lsp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    )
    send(
        p,
        {
            "jsonrpc": "2.0",
            "id": 0,
            "method": "initialize",
            "params": {"capabilities": {}},
        },
    )
    while recv(p).get("id") != 0:
        pass
    send(p, {"jsonrpc": "2.0", "method": "initialized", "params": {}})
