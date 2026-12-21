








                "--as=20000000000",
                "--no-cache",
                "-k",
                "-n",
                "19",
                "5",
                "90",
                "check",
                "nice",
                "prlimit",
                "timeout",
                prog,
            "internal"
            "panic" if "panicked at" in t else "",
            + (["--allow-holes"] if r[2].startswith("H") else [])
            + ["Lib.antt"]
            + extra
            [
            ]
            else "",
            if re.search(r"(: Internal:|internal error|internal:)", t)
            kinds[0] if kinds else "-",
            r[0],
            r[2],
            str(q.returncode),
        "exit 0:",
        "internal",
        "| else:",
        "| panic",
        )
        )
        c = (
        Counter((r[2], r[3]) for r in rs if r[2] != "0").most_common(9),
        kinds = [k for k in KIND.findall(t) if k not in ("note", "goal")]
        len(rs),
        mode,
        open(s + "/antt-project.json", "w", encoding="utf8").write(project_for(text))
        open(s + "/Lib.antt", "w", encoding="utf8").write(text)
        q = subprocess.run(c, cwd=s, capture_output=True)
        return (
        sum(1 for r in rs if r[2] == "0"),
        sum(1 for r in rs if r[4]),
        sum(1 for r in rs if r[5]),
        t = (q.stdout + q.stderr).decode("utf8", "replace")
        text = open(os.path.join(d, r[0]), encoding="utf8").read()
    )
    for l in open(os.path.join(d, "MANIFEST.tsv"), encoding="utf8")
    from .twins import project_for
    from twins import project_for
    l.rstrip("\n").split("\t")
    print(
    rows = list(ex.map(one, man))
    rs = [r for r in rows if r[1] == mode]
    with tempfile.TemporaryDirectory() as s:
"""twinrun.py PROG OUT.tsv DIR [MORE ARGUMENTS OF 'antt check'...]
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
]
def one(r):
except ImportError:  # run by its path
extra = sys.argv[4:]
for mode in sorted(set(r[1] for r in rows)):
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
import re
import resource
import subprocess
import sys
import tempfile
KIND = re.compile(r"^\S+?:\d+:\d+: (\w+):", re.M)
man = [
open(out, "w", encoding="utf8").write("".join("\t".join(r) + "\n" for r in rows))
prog, out, d = sys.argv[1:4]
resource.setrlimit(resource.RLIMIT_AS, (8_000_000_000, 20_000_000_000))
Runs PROG on every twin of DIR (twins.py's MANIFEST.tsv), each alone in a scratch project, 16 at a time (JOBS=n). OUT.tsv gets a row a
such tables, of two programs, are held together row by row."""
sys.dont_write_bytecode = True
try:
twin: twin, mode, exit, the first refusal's kind, 'panic', 'internal'. Prints counts by mode. Two
with ThreadPoolExecutor(int(os.environ.get("JOBS", "16"))) as ex:
