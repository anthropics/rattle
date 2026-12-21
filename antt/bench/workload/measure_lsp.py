













                        "languageId": "antt",
                        "text": f.read_text(encoding="utf-8"),
                        "uri": uri,
                        "version": 1,
                    "textDocument": {
                    }
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                and m["params"]["uri"] == uri
                break
                m.get("method") == "textDocument/publishDiagnostics"
                },
            "id": 0,
            "jsonrpc": "2.0",
            "method": "initialize",
            "params": {"capabilities": {}},
            ):
            break
            if (
            m = recv(p)
            n = int(v)
            p,
            sys.exit("server closed its output")
            {
            },
        )
        [bin_, "lsp"],
        f"(min {min(totals):.1f}, max {max(totals):.1f}); per document median "
        f"max {max(med_per):.1f} ms ({files[med_per.index(max(med_per))].name})"
        f"{len(files)} documents, {a.runs} sessions: total {statistics.median(totals):.1f} ms "
        f"{statistics.median(med_per):.2f} ms, p90 {sorted(med_per)[int(len(med_per) * 0.9)]:.2f} ms, "
        f.resolve()
        for f in (ROOT / r).rglob("*.core.antt")
        for r in a.roots
        if f.is_file()
        if k.lower() == b"content-length":
        if not line:
        if not line:
        k, _, v = line.partition(b":")
        line = line.strip()
        line = p.stdout.readline()
        p,
        pass
        pass
        per.append((time.perf_counter() - t0) * 1e3)
        pers.append(per)
        send(
        stderr=subprocess.DEVNULL,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        t0 = time.perf_counter()
        total, per = session(a.bin, files)
        totals.append(total)
        uri = f"file://{f}"
        while True:
        {
        },
    )
    )
    )
    )
    a = ap.parse_args()
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("bin")
    ap.add_argument("roots", nargs="*", default=["fixtures", "bench"])
    body = json.dumps(msg).encode()
    files = sorted(
    for _ in range(a.runs):
    for i, f in enumerate(files):
    main()
    med_per = [statistics.median(col) for col in zip(*pers, strict=True)]
    n = None
    p = subprocess.Popen(
    p.stdin.close()
    p.stdin.flush()
    p.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    p.wait(timeout=30)
    per: list[float] = []
    print(
    python3 bench/workload/measure_lsp.py BIN [--runs 5] [ROOT …]    (default roots: fixtures, bench)
    return json.loads(p.stdout.read(n))
    return total, per
    send(
    send(p, {"jsonrpc": "2.0", "id": 1, "method": "shutdown", "params": None})
    send(p, {"jsonrpc": "2.0", "method": "exit", "params": None})
    send(p, {"jsonrpc": "2.0", "method": "initialized", "params": {}})
    t_all = time.perf_counter()
    total = (time.perf_counter() - t_all) * 1e3
    totals, pers = [], []
    while recv(p).get("id") != 0:
    while recv(p).get("id") != 1:
    while True:
"""
"""Measure the language server analyzing many documents in one session — the one long-lived,
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
def main() -> None:
def recv(p) -> dict:
def send(p, msg: dict) -> None:
def session(bin_: str, files: list[Path]) -> tuple[float, list[float]]:
document, one after another, waiting for each one's diagnostics before opening the next (what an
editor session re-checking files looks like from the server's side), and reports the total and
from pathlib import Path
if __name__ == "__main__":
import argparse
import json
import statistics
import subprocess
import sys
import time
many-file process, where a pool of threads made once serves every analysis (docs/parallelism.md,
per-document times. Compare runs under different CPU affinities: the server sizes its pool from
ROOT = Path(__file__).resolve().parent.parent.parent
stage two). Opens every .core.antt file under the given roots as a
the parallelism available to the process, so `taskset -c 0` gives the single-threaded server.
