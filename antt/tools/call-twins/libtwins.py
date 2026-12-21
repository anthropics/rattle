


















                            a,
                            b,
                            doms[pos] if mode == "B" else "",
                            i,
                            mode,
                            os.path.relpath(p, root),
                            pos,
                            project,
                            tuple(rec),
                        (
                        )
                        continue
                    )
                    if mode == "B" and not (pos < len(doms) and doms[pos]):
                    specs.append(
                "panic" if "panicked at" in t else "",
                continue
                continue
                doms = sigs.get(name, [])
                for mode in ("S", "B", "H"):
                kinds[0] if kinds else "-",
                rec[i] = c
                sigs[m.group(1)] = simple_domains(m.group(2))
                spec[0],
                spec[1],
                spec[6],
                str(q.returncode),
                str(spec[2] + 1),
                str(spec[3] + 1),
                str(spec[5]),
            (
            )
            + " ("
            + " = _ in zzsame zzb "
            + ") zzjr"
            + ") zzrf"
            + "let zzb : "
            + "let zzm : ZZ0 = _ in zzsq {b = zzm} ("
            + (["--allow-holes"] if spec[6] == "H" else [])
            + [os.path.relpath(p, here)],
            + arg
            + dom
            + HEAD
            + HEAD
            + x[e + 3 :]
            + x[e + 3 :]
            base
            base + ["."], cwd=os.path.join(tree, project), env=env, capture_output=True
            c = calls(ln)
            capture_output=True,
            continue
            continue
            cwd=here,
            ej = top_eq(lines[j])
            env=env,
            for a, b, name, pos in spans:
            if c:
            if i + 1 < len(lines) and lines[i + 1].startswith(" "):
            if ln.startswith("--") or ln.startswith(" ") or not ln.strip():
            if m:
            lines[j] = lines[j][: ej + 3] + HEAD + lines[j][ej + 3 :]
            m = re.match(ANY_MARKS + r"([^\s=:(){}]+)(?: \{[^}]*\})? : (.*)$", ln)
            return os.path.relpath(d, root)
            x[: e + 3]
            x[: e + 3]
        "--as=20000000000",
        "--step-limit",
        "-k",
        "-n",
        "100000000",
        "19",
        "5",
        "600",
        "check",
        "exit 0:",
        "nice",
        "prlimit",
        "timeout",
        "| else:",
        "| panic",
        )
        )
        )
        )
        )
        Counter((r[6], r[7]) for r in rs if r[6] != "0").most_common(8),
        d = os.path.dirname(d)
        for i, ln in enumerate(lines):
        for i, spans in rec.items():
        for ln in lines:
        here = os.path.join(tree, spec[0])
        if j != i:
        if not f.endswith(".antt") or f.endswith(".core.antt"):
        if os.path.exists(os.path.join(d, "antt-project.json")):
        if project is None:
        kinds = [k for k in KIND.findall(t) if k not in ("note", "goal")]
        len(rs),
        lines = open(p, encoding="utf8").read().split("\n")
        lines[i] = (
        lines[i] = (
        lines[i] = ln[:a] + "?" + ln[b:]
        mode,
        open(p, "w", encoding="utf8").write(text)
        open(p, "w", encoding="utf8").write(twin(text, spec))
        p = os.path.join(d, f)
        p = os.path.join(tree, spec[1])
        prog,
        project = project_of(p)
        q = subprocess.run(
        rec = {}
        return "\n".join(lines)
        rows.append(
        sigs = {}
        subprocess.run(
        sum(1 for r in rs if r[6] == "0"),
        sum(1 for r in rs if r[8]),
        t = (q.stdout + q.stderr).decode("utf8", "replace")
        text = open(p, encoding="utf8").read()
        x = ln[:a] + "(zzidw zzm " + arg + ")" + ln[b:]
        x = ln[:a] + "zzb" + ln[b:]
    )
    ]
    _, _, i, a, b, _, mode, dom, recs = spec
    arg = ln[a:b]
    base = [
    d = os.path.dirname(p)
    e = top_eq(ln)
    else:
    env = dict(os.environ, ANTT_CACHE_DIR=os.path.join(tmp, "c%d" % w))
    for f in sorted(fs):
    for j in recs:
    for project in projects:
    for spec in specs[w::W]:
    from ..antt_words import ANY_MARKS
    from .twins import HEAD, Z, after_the_header, calls, simple_domains, top_eq
    from antt_words import ANY_MARKS
    from twins import HEAD, Z, after_the_header, calls, simple_domains, top_eq
    if mode == "H":
    if mode == "S":
    lines = text.split("\n")
    lines.insert(after_the_header(lines), Z)
    ln = lines[i]
    print(
    return "\n".join(lines)
    return None
    return rows
    rows = []
    rows = sorted(r for rs in ex.map(worker, range(W)) for r in rs)
    rs = [r for r in rows if r[5] == mode]
    shutil.copytree(root, tree)
    tree = os.path.join(tmp, "w%d" % w)
    while d.startswith(root):
"""libtwins.py PROG OUT.tsv ROOT
# (importing antt_words must leave no __pycache__ in the source tree)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
(Exit 2, NoModule: a file that no 'mod' line names; its twins say nothing.) Prints counts by mode. libcompare.py holds two such tables together. WORKERS=n copies of ROOT are made under TMP (default 8,
/tmp) and removed at the end."""
ALONE, in the project whose antt-project.json stands nearest above it, the other modules as written and out of a warm cache.
B or H applied at that argument (S and B with an 'unfold … in' at the head of every such clause of the module). The module is then checked
def project_of(p):
def twin(text, spec):
def worker(w):
except ImportError:  # run by its path
except ImportError:  # run by its path
for d, _, fs in sorted(os.walk(root)):
for mode in ("S", "B", "H"):
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
import re
import shutil
import subprocess
import sys
import tempfile
KIND = re.compile(r"^\S+?:\d+:\d+: (\w+):", re.M)
one-line clause with a recursive call in a module under ROOT, and every explicit argument of such a call: the module with twins.py's mode S,
open(out, "w", encoding="utf8").write("".join("\t".join(r) + "\n" for r in rows))
OUT.tsv gets a row a twin: project, file, line, column, position, mode, exit, the first refusal's kind, 'panic'.
prog, out, root = sys.argv[1], sys.argv[2], os.path.abspath(sys.argv[3])
projects = sorted({s[0] for s in specs})
shutil.rmtree(tmp, ignore_errors=True)
specs = []
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
tmp = tempfile.mkdtemp(prefix="libtwins-", dir=os.environ.get("TMP", "/tmp"))
try:
try:
Twins of REAL library modules, one argument at a time. ROOT holds copies of libraries' trees (say of lib/ and port/). For every top-level
W = int(os.environ.get("WORKERS", "8"))
with ThreadPoolExecutor(W) as ex:
