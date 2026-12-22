








                    "",
                    "",
                    "-",
                    "0",
                    "0",
                    "0",
                    "no report, exit %d" % r.returncode,
                    "|".join(e["kind"] for e in x["errors"]),
                    ((x.get("kernel") or {}).get("body_hash") or "")[:16],
                    p,
                    p,
                    panic,
                    panic,
                    str(len(x.get("obligations") or [])),
                    str(x["steps"]["elaboration"]),
                    str(x["steps"]["kernel"]),
                    x["name"],
                    x["status"],
                "--as=20000000000",
                "--no-cache",
                "-k",
                "-n",
                "120",
                "19",
                "5",
                "nice",
                "prlimit",
                "report",
                "timeout",
                (
                (
                )
                )
                prog,
            )
            + (["--allow-holes"] if "?" in code or "{!" in code else [])
            + ["Lib.antt"]
            + more
            [
            ]
            ]
            d = json.loads(r.stdout)
            for l in raw.decode("utf8", "replace").split("\n")
            if not l.lstrip().startswith("--")
            l
            project_for(raw.decode("utf8", "replace"))
            return [
            rows.append(
        )
        )
        )
        cmd = (
        code = "\n".join(
        except Exception:
        for x in d["declarations"]:
        open(s + "/antt-project.json", "w", encoding="utf8").write(
        open(s + "/Lib.antt", "wb").write(raw)
        panic = "panic" if b"panicked at" in r.stderr + r.stdout else ""
        r = subprocess.run(cmd, cwd=s, capture_output=True)
        raw = open(p, "rb").read()
        return rows
        rows = []
        try:
    "files with a panic",
    "files",
    "no report",
    "rows",
    argv = argv[: argv.index("--")]
    for d, _, fs in os.walk(root)
    for f in fs
    for root in roots
    from .twins import project_for
    from twins import project_for
    if f.endswith(".antt")
    len(files),
    len(rows),
    len({r[0] for r in rows if r[7]}),
    more = argv[argv.index("--") + 1 :]
    os.path.join(d, f)
    rows = [r for rs in ex.map(one, files) for r in rs]
    sum(1 for r in rows if r[1] == "-"),
    with tempfile.TemporaryDirectory() as s:
"""table.py PROG OUT.tsv DIR... [-- MORE ARGUMENTS OF 'antt report'...]
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
'has-holes', and antt exits 1 on it). A run that gave no report has one row, with the name '-' and its exit status. A
'panic' where the run printed one, and how many blanks it leaves unsolved (a sketch that leaves one keeps the status
)
)
argv = sys.argv[1:]
def one(p):
except ImportError:  # run by its path
file, name, status, the kinds of its refusals, elaboration steps, kernel steps, the kernel's hash of its body,
files = sorted(
from concurrent.futures import ThreadPoolExecutor
if "--" in argv:
import json
import os
import resource
import subprocess
import sys
import tempfile
more = []
open(out, "w", encoding="utf8").write("".join("\t".join(r) + "\n" for r in rows))
print(
prog, out, roots = argv[0], argv[1], argv[2:]
resource.setrlimit(resource.RLIMIT_AS, (8_000_000_000, 20_000_000_000))
Runs 'PROG report' on every .antt under the DIRs, each alone in a scratch project, 16 at a time (JOBS=n). OUT.tsv gets a row a DECLARATION:
sys.dont_write_bytecode = True
text with a hole is run under --allow-holes. compare.py holds two such tables together."""
try:
with ThreadPoolExecutor(int(os.environ.get("JOBS", "16"))) as ex:
