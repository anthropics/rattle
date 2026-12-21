#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Lays the translator's drafts out as an AnTT library, has antt check it, and prints the verdict.

  check.py [--over] WORK ANTT [--all | LEAN_NAME...]
  check.py --library WORK ANTT

WORK/out/draft holds the drafts. ANTT is antt's folder, for its libraries; the programs antt and antt-core come from PATH.
With --over, the drafts import the library in ../src, which mounts ../coded, and the modules that they need are checked first. --library checks the whole library and ../examples, and reads no drafts.
With names, only what they need is checked, and each must be proved. With none, all is checked; with --all, all must pass.
If Final.grh is among them, grh/src is checked too, and its theorem grh is shown. With --over, its Facts and Riemann are those of grh/over, and of the names only Final.grh is shown.
A declaration that was not translated, or that antt refuses, is left out with all that uses it (WORK/left-out.tsv).
Nothing stands in for it: no hole, and no axiom but the three in AXIOMS.

Environment: JOBS (threads), BATCH_MB (text for one run of antt), STEPS and TASK_MEMORY (limits of one task; over the library, STEPS is for antt-core alone).
Exit status: 0 passed; 1 what was asked for wasn't translated, or antt refused it; 2 called wrongly; 3 no verdict: a limit was reached, or a program failed.
"""

import bisect
import json
import os
import re
import shutil
import subprocess
import sys
import time
import traceback
from array import array
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ALONE = sys.argv[1:2] == ["--library"]
OVER = ALONE or sys.argv[1:2] == ["--over"]
# The library of the drafts, and the library that has Base.
LIB, BASE = ("proof", "mathlib") if OVER else ("ml", "ml")
# The module that declares eps
CHOICE = "coded.Choice" if OVER else "ml.Base.Choice"
AXIOMS = ["Prim.Axiom.ac", "Prim.Axiom.lem", CHOICE + ".eps"]
EXTENSIONS = ["nat"]
# What the kernel must print of eps: its type, and that this type merely has an element by the other two axioms.
EPS = f'axiom "{CHOICE}.eps" {{ℓ}} : "{CHOICE}.Eps" {{ℓ}}\n'
EPS_EXISTS = f' : "Prim.∥◌∥₁" {{ℓ + 1}} ("{CHOICE}.Eps" {{ℓ}})\n'
GRH = '"bridge.Riemann.grh" : "bridge.Statement.GeneralizedRiemannHypothesis"\n'
TOP = Path(__file__).resolve().parent.parent
try:
    JOBS = int(os.environ.get("JOBS") or len(os.sched_getaffinity(0)))
    BATCH = int(os.environ.get("BATCH_MB") or 400) * 10**6
except ValueError:
    print("JOBS and BATCH_MB must be whole numbers", file=sys.stderr)
    sys.exit(2)
STEPS = ["--step-limit", os.environ.get("STEPS", "500000000")]
LIMITS = ["-j", str(JOBS), "--memory-limit", os.environ.get("TASK_MEMORY", "8GiB")]
START = time.time()


def say(text):
    print(f"[{time.time() - START:.0f} s] {text}", flush=True)


def fail(status, text):
    print("FAILED: " + text, flush=True)
    sys.exit(status)


def status_of(code):
    """Our exit status for a run of antt or antt-core that didn't pass."""
    return code if code in (1, 2) else 3


def clear(folder):
    if folder.exists():
        shutil.rmtree(folder)


def draft(path):
    """The module's name, and its declarations in order."""
    with open(path, encoding="utf-8") as f:
        return json.loads(next(f))["module"], [json.loads(line) for line in f]


def text_of(d):
    """The declaration's text, or None if the translator gave no body."""
    if d["kind"] in ("data", "text"):
        return d["sig"]
    body = d.get("term") or d.get("body")
    return d["sig"] + "\n" + body if body else None


def compares(d):
    """False if the draft held-type-X doesn't list the library's X among its uses: a test for slips.
    A numeric X stands for a row of port/base/NAMES.tsv and isn't tested."""
    x = d["name"].removeprefix("held-type-")
    if x == d["name"] or x.isdigit():
        return True
    uses = d["uses"] + d["term_uses"]
    return any(u[0] == x and u[1].startswith(BASE + ".") for u in uses)


def index(path):
    module, ds = draft(path)
    rows, imports = [], set()
    for d in ds:
        text = text_of(d) if compares(d) else None
        uses = [u for u in d["uses"] + d["term_uses"] if u[1].startswith(LIB + ".")]
        made = [u for u in uses if not u[1].startswith(BASE + ".Base.")]
        imports.update(u[1][len(LIB) + 1 :] for u in made)
        names = [d["name"], *d.get("names", [])]
        size = len(text.encode()) if text else 0
        rows.append((names, d["lean"], size, "\n".join({u[0] for u in made})))
    return path, module, rows, imports - {module}


def write(job):
    """Writes one module with the declarations that are kept. Gives the first line of each."""
    path, target, kids, keep = job
    module, ds = draft(path)
    by, texts = {}, []
    for k in keep:
        texts.append(text_of(ds[k]))
        for name, home, *there in ds[k]["uses"] + ds[k]["term_uses"]:
            if home not in ("Prim", f"{LIB}.{module}"):
                by.setdefault(home, set()).add(" as ".join([*there, name]))
    head = [f"pub mod {k}" for k in kids]
    head += [f"from {m} use {', '.join(sorted(by[m]))}" for m in sorted(by)]
    line, starts = len(head) + 2, []
    for t in texts:
        starts.append(line)
        line += t.count("\n") + 2
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("\n".join(head) + "\n\n" + "\n\n".join(texts) + "\n", "utf-8")
    return starts


def named(path):
    """The paths into the library that the file mentions, and its private child modules."""
    text = path.read_text("utf-8")
    paths = re.findall(rf"(?<![\w.'-]){BASE}\.([^\s(){{}}⦃⦄,;]+)", text)
    return set(paths), re.findall(r"^mod (\S+)$", text, re.M)


class Module:
    def __init__(self, path, name, imports):
        self.path, self.name, self.imports = path, name, imports
        self.ids, self.kept, self.starts, self.level = [], None, [], None


class Run:
    def __init__(self, work, antt, pool):
        self.work, self.pool = work, pool
        self.tree, self.top, self.cache = work / "tree", work / "top", work / "cache"
        self.env = {**os.environ, "ANTT_CACHE_DIR": str(self.cache), "TERM": "dumb"}
        self.mounts = {"std": str(antt / "lib"), "native": str(antt / "lib/native")}
        self.reals = {
            "reals": str(antt / "lib/reals"),
            "reals_classical": str(antt / "lib/reals-classical"),
        }
        if OVER:
            self.mounts |= self.reals | {"solver": str(antt / "lib/solver")}
            self.below = {**self.mounts, "coded": str(work / "coded")}
            self.mounts = {**self.mounts, BASE: str(work / "library")}
        self.modules, self.out = {}, {}  # out: what is left out, and why
        self.name, self.lean, self.size, self.home, self.needs = [], [], [], [], []

    def load(self, files):
        ids, needs = {}, []
        for path, name, rows, imports in self.pool.map(index, files):
            plain = re.fullmatch(r"(?i)(?!base\b|lib$)[\w'-]+(\.[\w'-]+)*", name)
            if not plain or name in self.modules:
                fail(3, f"a draft may not have this module name: {name!r}")
            m = self.modules[name] = Module(path, name, imports)
            for names, lean, size, uses in rows:
                i = len(self.name)
                m.ids.append(i)
                if not ids.keys().isdisjoint(names):
                    fail(3, f"two drafts have the name {names[0]}")
                ids.update((n, i) for n in names)
                self.name.append(names[0])
                self.lean.append(lean)
                self.size.append(size)
                self.home.append(name)
                needs.append(uses)
        for i, uses in enumerate(needs):
            found = [ids.get(n, -1) for n in uses.split("\n")] if uses else []
            if not self.size[i] or -1 in found:
                self.out[i] = "not translated"
            self.needs.append(array("i", (j for j in found if j not in (i, -1))))
            needs[i] = None
        for m in self.modules.values():
            m.imports = [self.modules[x] for x in m.imports if x in self.modules]
        todo = list(self.modules.values())
        level = 0
        while todo:
            ready = [m for m in todo if all(x.level is not None for x in m.imports)]
            if not ready:
                fail(
                    3,
                    "modules import each other in a circle, at or below "
                    + todo[0].name,
                )
            for m in ready:
                m.level = level
            todo = [m for m in todo if m.level is None]
            level += 1
        self.order = sorted(self.modules.values(), key=lambda m: (m.level, m.name))

    def narrow(self, roots):
        """Keeps what the roots need."""
        seen, todo = set(roots), list(roots)
        while todo:
            new = [j for j in self.needs[todo.pop()] if j not in seen]
            seen.update(new)
            todo += new
        self.wanted = seen

    def project(self, folder, name, mounts):
        folder.mkdir(parents=True, exist_ok=True)
        doc = {"name": name, "mounts": mounts, "native-extensions": EXTENSIONS}
        (folder / "antt-project.json").write_text(json.dumps({**doc, "axioms": AXIOMS}))

    def lay(self):
        """A new tree and an empty cache: the base or a copy of the library, the modules that hold only others, then the drafts."""
        for folder in (self.tree, self.top, self.cache):
            clear(folder)
        (self.tree / "src").mkdir(parents=True)
        (self.tree / "src/Lib.antt").write_text("" if OVER else "pub mod Base\n")
        if OVER:
            clear(self.work / "library")
            shutil.copytree(TOP / "src", self.work / "library/src")
            self.project(self.work / "library", BASE, self.below)
            clear(self.work / "coded")
            shutil.copytree(TOP / "coded/src", self.work / "coded/src")
            self.project(self.work / "coded", "coded", {"std": self.mounts["std"]})
        else:
            base = TOP / "tools/translate/base/src"
            shutil.copytree(base / "Base", self.tree / "src/Base")
            shutil.copy(base / "Base.antt", self.tree / "src")
        self.project(self.tree, LIB, self.mounts)
        self.project(self.top, "top", {**self.mounts, LIB: str(self.tree)})
        (self.top / "src").mkdir()
        (self.top / "src/Lib.antt").write_text("pub mod All\n")
        self.kids = {}
        for name in self.modules:
            parts = name.split(".")
            for k in range(len(parts)):
                self.kids.setdefault(".".join(parts[:k]), set()).add(parts[k])
        for name, kids in self.kids.items():
            if name not in self.modules:
                path = self.file(name or "Lib")
                path.parent.mkdir(parents=True, exist_ok=True)
                with open(path, "a", encoding="utf-8") as f:
                    f.writelines(f"pub mod {k}\n" for k in sorted(kids))
        self.renew(self.order)

    def file(self, name):
        return self.tree / "src" / (name.replace(".", "/") + ".antt")

    def renew(self, modules):
        """Leaves out what uses something left out, and writes the modules that change. The modules come in order of imports."""
        jobs = []
        for m in modules:
            keep = []
            for k, i in enumerate(m.ids):
                if i in self.wanted and i not in self.out:
                    if self.out.keys().isdisjoint(self.needs[i]):
                        keep.append(k)
                    else:
                        self.out[i] = "uses " + next(
                            self.name[j] for j in self.needs[i] if j in self.out
                        )
            if keep != m.kept:
                m.kept = keep
                jobs.append(m)
        work = [
            (m.path, self.file(m.name), sorted(self.kids.get(m.name, ())), m.kept)
            for m in jobs
        ]
        for m, starts in zip(jobs, self.pool.map(write, work), strict=True):
            m.starts = starts

    def antt(self, folder, command, *flags):
        # The library must check under antt's default step limit, as it does for its users.
        call = ["antt", command, *LIMITS, *([] if OVER else STEPS), *flags, "src"]
        return subprocess.run(
            call, cwd=folder, env=self.env, capture_output=True, text=True
        )

    def bridge(self):
        folder = self.work / "bridge"
        clear(folder)
        shutil.copytree(TOP / "grh/src", folder / "src")
        for name in ("Facts.antt", "Riemann.antt") if OVER else ():
            shutil.copy(TOP / "grh/over" / name, folder / "src")
        mounts = {**self.mounts, **self.reals, LIB: str(self.tree)}
        self.project(folder, "bridge", mounts)
        return folder

