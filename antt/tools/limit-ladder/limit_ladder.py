#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""limit_ladder.py: runs texts that are right under ladders of small limits, and fails if antt calls one of them refused.

usage: limit_ladder.py fixtures --antt PROGRAM --work DIR [--tree TREE] [--jobs N] [--only GLOB] [--every K] [--timeout S]
       limit_ladder.py choices --antt PROGRAM --work DIR [--jobs N] [--every K] [--timeout S]
       limit_ladder.py projects --antt PROGRAM --work DIR [--tree TREE] [--project DIR]... [--rattle-logic DIR] [--jobs N]
                                [--threads J] [--process-memory SIZE] [--timeout S]
       limit_ladder.py --cases

README.md beside this file says what each mode runs, what the last line means, and which controls a run carries.
--cases runs this tool's own cases, which need no antt.
"""

import argparse
import collections
import concurrent.futures
import fnmatch
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time

CLEAN, FAULT, COULD_NOT_RUN = 0, 1, 3

# The kinds of error that blame nobody's text: a limit was met, or the declaration rests on one that was not admitted.
BLAMELESS = ("ResourceLimit", "DependsOnUnadmitted")

# An error's line in what "antt check" prints: FILE:LINE:COLUMN: Kind: words.
ERROR_LINE = re.compile(r"^[^\s:][^\s]*:\d+:\d+: ([A-Z][A-Za-z]+):", re.M)

# A sign of a fault of antt's own in what a run prints.
OWN_FAULT = re.compile(r"panicked at|internal error")

# The ladders of "projects". antt refuses --arena-nodes under 65536 as a usage error, so that is the lowest rung.
RUNGS = {
    "memory-limit": [
        "256MiB",
        "128MiB",
        "64MiB",
        "32MiB",
        "16MiB",
        "8MiB",
        "4MiB",
        "2MiB",
        "1MiB",
    ],
    "arena-nodes": [
        "50000000",
        "20000000",
        "10000000",
        "5000000",
        "2000000",
        "1000000",
        "500000",
        "200000",
        "100000",
        "65536",
    ],
    "step-limit": ["1000000", "100000", "20000", "5000", "1000"],
}

# The rungs of "fixtures" that are the same for every fixture whose tasks take fewer steps.
ABOVE = (15_000, 105_000, 900_000)

# The memory limits under which each fixture is run. Few fixtures meet them, so they need not bite.
FIXTURE_MEMORY = ("1MiB", "2MiB", "4MiB", "8MiB", "16MiB")

# "choices": a tactic that is dear to a bound of its own, and another way behind it. No limit may choose between them.
CHOICE = """-- expect: accept
-- flags: --allow-holes
from Prim.Native.Nat use ℕ, zero, suc, ◌+◌

data L : Type 0 where
  nil : L
  cons : %(types)s → L → L

abbrev mk : ℕ → L → L
mk zero a = a
mk (suc n) a = mk n (cons %(values)s a)

abbrev ln : L → ℕ → ℕ
ln nil x = x
ln (cons %(names)s r) x = ln r (x + 1)

data Q (n : ℕ) : Type 0 where
  q1 q2 : Q n

abbrev any : (n : ℕ) → Q n
any n = q2

record C (n : ℕ) : Type 0 where
  it : Q n

instance abbrev dear : C (ln (mk %(long)d nil) 0)
dear = record { it = q1 }

instance abbrev other : C (suc %(long)d)
other = record { it = q2 }

abbrev looked_up : {n : ℕ} ⦃c : C n⦄ → Q n
looked_up ⦃c⦄ = c.it

abbrev u : Q (ln (mk %(long)d nil) 0) → Q %(long)d
u h = %(body)s
"""
# Other places where the dear work is done: DEAR computes to LONG.
CHOICE_PLACES = (
    "first_of (assumption (let x : Q LONG = h in x), search only any)",
    "first_of (search only (let x : Q LONG = h in x), search only any)",
    "first_of (first_of (cc, assumption), search only any)",
    "first_of (rw (let e : Path ℕ LONG (DEAR) = λ i. LONG in e), search only any)",
    "first_of (simp (let e : Path ℕ LONG (DEAR) = λ i. LONG in e), search only any)",
    "elim zero [ zero ↦ first_of (assumption, search only any) | suc k ↦ q1 ]",
    "go h\n  where\n    go : Q (DEAR) → Q LONG\n    go g = first_of (assumption, search only any)",
    "let n : ℕ = _ in let x : Q n = first_of (assumption, search only any) in x",
    "found\n  where\n    found : Q LONG\n    found = looked_up\n\nabbrev v : Q (DEAR) → Q LONG\nv h = ?",
)
# A row whose first call is refused in long words, before a call that holds much.
AFTER_WORDS = """-- expect: accept
from Prim.Native.Nat use ℕ, zero, suc

data L : Type 0 where
  nil : L
  cons : ℕ → L → L
  two : L → L → L

abbrev mk : ℕ → L → L
mk zero a = a
mk (suc n) a = mk n (cons n a)

abbrev mk2 : ℕ → L → L
mk2 zero a = a
mk2 (suc n) a = mk2 n (cons n a)

abbrev u : (any : (x y : L) → Path L x y) (g : L → L) (q : (L → L) → L) (a : L) (e : (x : L) → Path L (g (cons 0 x)) x)
    (h : Path L (g (mk2 %(long)d a)) %(wide)s) → Path L (g (mk %(long)d a)) %(wide)s
u any g q a e h = first_of (%(tactic)s (e nil), search only h steps %(steps)d, search only any)
"""
CHOICE_TACTICS = ("search", "grind", "grind_qf")
CHOICE_STEPS = [n * 100_000 for n in (3, 7, 10, 13, 14, 17, 20, 25, 33, 45, 70, 120)]
CHOICE_MEMORY = [
    "%dMiB" % n for n in (8, 12, 16, 18, 20, 22, 24, 32, 48, 64, 96, 128, 256, 512)
]

# The projects of the tree that "projects" runs, each by its path below the tree.
PROJECTS = [
    "lib",
    "lib/native",
    "lib/native-text",
    "port/cubical",
    "port/collections",
    "port/seplogic",
]

# The control: "dear" takes over 100,000 steps, and "bad" is wrong at every limit.
WRONG_ON_PURPOSE = """data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

data Bool : Type 0 where
  false true : Bool

pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev mul : ℕ → ℕ → ℕ
mul zero n = zero
mul (suc m) n = add n (mul m n)

abbrev even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

dear : Id Bool (even (mul 300 300)) true
dear = refl

bad : ℕ
bad = true
"""
# A file with no fault of its own, which imports the one above: the only error that blames a text is an imported module's.
IMPORTS_THE_WRONG = """from control.Wrong use ℕ

fine : ℕ → ℕ
fine n = n
"""
# Steps enough for everything in the control but "dear".
CONTROL_STEPS = "10000"


class CannotRun(Exception):
    """The run cannot begin or cannot be believed; its words go into the last line."""


class Run:
    """One run of antt: what it was run on, under which rung of which ladder, and how it ended."""

    def __init__(self, what, ladder, rung):
        self.what, self.ladder, self.rung = what, ladder, rung
        # the exit status; negative for a signal; None if the time ran out
        self.exit = None
        self.kinds = collections.Counter()  # the errors shown, by kind
        self.own_faults = 0  # signs of a fault of antt's own
        self.unread = False  # "antt report" gave nothing that can be read
        self.modules = 0  # how many imported modules the report lists
        self.moved = []  # what is admitted as another term than at the default limits
        self.contents = {}  # contents_of
        self.early = []  # what meets a limit that lies above what it took at the default limits
        self.output = ""  # kept only for a run that is not clean

    def blamed(self):
        """How many errors blame the text."""
        return sum(n for kind, n in self.kinds.items() if kind not in BLAMELESS)

    def amiss(self):
        """Why this run of a right text is not clean, in words; empty if it is."""
        why = []
        if self.exit is None:
            why.append("ran out of time")
        elif self.exit not in (0, 3):
            why.append("exit %d" % self.exit)
        if self.blamed():
            others = sorted(kind for kind in self.kinds if kind not in BLAMELESS)
            why.append("blames the text: " + ",".join(others))
        if self.own_faults:
            why.append("a panic or an internal error")
        if self.unread:
            why.append("no report")
        if self.early:
            why.append("stops below its own figure: " + ",".join(self.early))
        if self.moved:
            why.append("another term: " + ",".join(self.moved))
        # (A limit that was met shows its error, so a 3 without one came of something else. Not so where the term arena is full: antt then ends the whole run with one line.)
        if (
            self.exit == 3
            and not self.kinds["ResourceLimit"]
            and self.ladder != "arena-nodes"
        ):
            why.append("exit 3 and no ResourceLimit shown")
        return "; ".join(why)

    def name(self):
        at = (
            "the default limits"
            if self.ladder == "default"
            else "--%s %s" % (self.ladder, self.rung)
        )
        return "%s at %s" % (self.what, at)

    def row(self):
        kinds = " ".join("%s=%d" % kn for kn in sorted(self.kinds.items()))
        shown = "timeout" if self.exit is None else str(self.exit)
        return "\t".join(
            [
                self.what,
                self.ladder,
                self.rung,
                shown,
                str(self.blamed()),
                str(self.own_faults),
                kinds,
                self.amiss(),
            ]
        )


def call(argv, cwd, seconds):
    """Runs argv. Gives the exit status (None if the time ran out), standard output, and standard error."""
    try:
        # (a session of its own, so that the copies of itself that antt forks end with it when the time runs out)
        run = subprocess.Popen(
            argv,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
    except OSError as e:
        raise CannotRun("%s cannot be run: %s" % (argv[0], e)) from e
    try:
        out, err = run.communicate(timeout=seconds)
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, signal.SIGKILL)
        run.communicate()
        return None, "", ""
    return (
        run.returncode,
        out.decode("utf-8", "replace"),
        err.decode("utf-8", "replace"),
    )


def flags_of(ladder, rung):
    return [] if ladder == "default" else ["--" + ladder, rung]


def errors_of(report):
    """Every error of a report of "antt report": the file's own and its imports', and what stopped either.

    The file's declarations stand under "declarations"; those of an imported module, an entry of "modules", under "declaration_reports".
    """
    parts = [(report, "declarations")]
    parts += [(m, "declaration_reports") for m in report.get("modules") or []]
    for part, key in parts:
        for declared in part.get(key) or []:
            yield from declared.get("errors") or []
        if part.get("stopped"):
            yield part["stopped"]


def notes_of(report):
    """Every note of a report of "antt report", the file's own and its imports'."""
    parts = [(report, "declarations")]
    parts += [(m, "declaration_reports") for m in report.get("modules") or []]
    for part, key in parts:
        for declared in part.get(key) or []:
            yield from declared.get("notes") or []


def read_report(run, out, err):
    """Fills run from what "antt report" printed. Gives the report, or None."""
    run.own_faults = len(OWN_FAULT.findall(out + err))
    try:
        report = json.loads(out)
    except ValueError:
        run.unread = True
        return None
    for e in errors_of(report):
        # (antt goes by an error's "limit", whatever its kind)
        run.kinds["ResourceLimit" if e.get("limit") else e.get("kind", "?")] += 1
    run.modules = len(report.get("modules") or [])
    run.own_faults += len(report.get("caught") or [])
    run.own_faults += sum(1 for n in notes_of(report) if n.get("kind") == "internal")
    return report


def terms_of(report):
    """The kernel's hashes of each admitted declaration, by name."""
    admitted = [
        d
        for d in (report or {}).get("declarations") or []
        if d.get("status") == "admitted" and d.get("kernel")
    ]
    return {
        d["name"]: (d["kernel"]["interface_hash"], d["kernel"]["body_hash"])
        for d in admitted
    }


def figures_of(report):
    """By name, the steps of the dearest task, by which the cache tells under which limits a declaration may be taken again."""
    found = {}
    for d in (report or {}).get("declarations") or []:
        steps = d.get("steps") or {}
        tasks = (steps.get("largest_task") or {}).values()
        found[d.get("name")] = max([steps.get("generated") or 0, *tasks])
    return found


def stopped_early(report, took, ladder, rung):
    """The declarations that met the step limit, though they took less at the default limits."""
    return sorted(
        d["name"]
        for d in (report or {}).get("declarations") or []
        if ladder == "step-limit"
        and "name" in d
        and took.get(d["name"], int(rung) + 1) <= int(rung)
        and any(e.get("limit") == ladder for e in d.get("errors") or [])
    )


def read_check(run, out, err):
    """Fills run from what "antt check" printed."""
    text = out + err
    run.kinds.update(ERROR_LINE.findall(text))
    run.own_faults = len(OWN_FAULT.findall(text))


def rungs_of(report):
    """The step limits under which a fixture is run, read off its own report at the default limits.

    For what the dearest task of each declaration takes, in elaboration and in the kernel: one step less, and each eighth of it. And from
    the dearest of all downward, each rung nine tenths of the last. The first finds the limits that stop one declaration and
    spare the next; the second the limits that stop a task half-way. And above the dearest: twice that, and ABOVE, for a try that is
    left out where few steps are left.
    """
    costs = set()
    for declared in report.get("declarations") or []:
        task = (declared.get("steps") or {}).get("largest_task") or {}
        costs.update(
            n for n in (task.get("elaboration") or 0, task.get("kernel") or 0) if n > 8
        )
    rungs = set()
    for n in costs:
        rungs.add(n - 1)
        rungs.update(n * k // 8 for k in range(1, 8))
    n = max(costs, default=0)
    rungs.update(above for above in (2 * n, *ABOVE) if above > n > 0)
    while n >= 16:
        rungs.add(n)
        n = n * 9 // 10
    return sorted(n for n in rungs if n >= 4)


def header_of(text):
    """A surface fixture's verdict and flags, from its header; (None, []) for a file of "mod" lines, which has none."""
    lines = text.split("\n")
    if not lines[0].startswith("-- expect: "):
        return None, []
    flags = []
    for line in lines[1:]:
        if not line.startswith("-- "):
            break
        if line.startswith("-- flags:"):
            flags = line[len("-- flags:") :].split()
    return lines[0][len("-- expect: ") :].split()[0], flags


def lay_the_choices(work):
    """The texts of "choices", each with its name."""
    folder = os.path.join(work, "choices")
    os.makedirs(folder)
    with open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8") as f:
        f.write('{"name":"choices","src":".","native-extensions":["nat"]}\n')
    found = []
    for fields in (1, 12, 30):
        for long in (60_000, 220_000, 300_000, 450_000, 800_000):
            bounded = [
                "%s steps %d" % (tactic, long * k // 2)
                for tactic in CHOICE_TACTICS
                for k in (2, 3, 6)
            ]
            tactics = ("assumption", "cc", *CHOICE_TACTICS, *bounded)
            dear = "ln (mk %d nil) 0" % long
            bodies = ["first_of (%s, search only any)" % it for it in tactics] + [
                it.replace("DEAR", dear).replace("LONG", str(long))
                for it in CHOICE_PLACES
            ]
            for k, body in enumerate(bodies):
                name = "C%d_%d_%d" % (fields, long, k)
                text = CHOICE % {
                    "types": " → ".join(["ℕ"] * fields),
                    "values": " ".join(["n"] * fields),
                    "names": " ".join("a%d" % i for i in range(fields)),
                    "long": long,
                    "body": body,
                }
                path = os.path.join(folder, name + ".antt")
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
                found.append((path, name))

    def wide(a, b):
        half = (a + b) // 2
        return (
            "(cons %d x)" % a
            if b - a == 1
            else "(two %s %s)" % (wide(a, half), wide(half, b))
        )

    for long in range(20_000, 60_001, 1_000):
        for k, tactic in enumerate(("cc only", "simp", "grind_qf only")):
            name = "W%d_%d" % (long, k)
            path = os.path.join(folder, name + ".antt")
            with open(path, "w", encoding="utf-8") as f:
                f.write(
                    AFTER_WORDS
                    % {
                        "long": long,
                        "wide": "(q (λ x. %s))" % wide(0, 4096),
                        "tactic": tactic,
                        "steps": long * 28 // 10 + 60_000,
                    }
                )
            found.append((path, name))
    with open(os.path.join(folder, "Lib.antt"), "w", encoding="utf-8") as f:
        f.write("".join("mod %s\n" % name for _, name in found))
    return found


def one_fixture(options, path, name):
    """A fixture at the default limits, and then under each rung of its ladder."""
    with open(path, encoding="utf-8") as f:
        _, flags = header_of(f.read())
    runs = []

    def under(ladder, rung):
        run = Run(name, ladder, rung)
        argv = [
            options.antt,
            "report",
            "--no-cache",
            "--process-memory",
            options.process_memory,
        ]
        run.exit, out, err = call(
            argv + flags + flags_of(ladder, rung) + [path],
            options.work,
            options.timeout,
        )
        report = read_report(run, out, err) if run.exit is not None else None
        terms = terms_of(report)
        run.moved = sorted(n for n in terms if by_default.get(n, terms[n]) != terms[n])
        run.early = stopped_early(report, took, ladder, rung)
        if run.amiss():
            run.output = out + err
        runs.append(run)
        return report

    by_default, took = {}, {}
    report = under("default", "")
    by_default.update(terms_of(report))
    took.update(figures_of(report))
    if runs[0].exit == 0 and report is not None:
        chooses = options.mode == "choices"
        for n in CHOICE_STEPS if chooses else rungs_of(report):
            under("step-limit", str(n))
        for size in CHOICE_MEMORY if chooses else FIXTURE_MEMORY:
            under("memory-limit", size)
    return runs


def contents_of(cache):
    """The hash of what each module holds, off the heads of the files that a check has written; of the modules that reach no refusal."""
    heads = {}
    for file in os.listdir(cache):
        if file.endswith(".oantt"):
            with open(os.path.join(cache, file), "rb") as f:
                head = f.read(1 << 20).split(b"\n--@ head ")[0]
            content = re.search(rb"^--@ content (\S+)", head, re.M)
            if content and not re.search(rb"^--@ (refused|skipped) \[.+\]", head, re.M):
                imports = re.findall(rb"^--@ import (\S+)", head, re.M)
                heads[file[: -len(".oantt")]] = (content.group(1), imports)
    while True:
        whole = {
            module: head
            for module, head in heads.items()
            if all(i.decode() in heads or i.startswith(b"Prim") for i in head[1])
        }
        if len(whole) == len(heads):
            return {module: head[0] for module, head in heads.items()}
        heads = whole


def one_project(options, name, folder, ladder, rung):
    run = Run(name, ladder, rung)
    argv = [
        options.antt,
        "check",
        "-j",
        str(options.threads),
        "--process-memory",
        options.process_memory,
    ]
    with tempfile.TemporaryDirectory(dir=options.work) as cache:
        run.exit, out, err = call(
            ["env", "ANTT_CACHE_DIR=" + cache] + argv + flags_of(ladder, rung) + ["."],
            folder,
            options.timeout,
        )
        run.contents = contents_of(cache)
    read_check(run, out, err)
    if run.amiss():
        run.output = out + err
    return run


def lay_the_control(work):
    """The project of the text that is wrong on purpose and the file that imports it. Gives its folder and the two texts' paths."""
    folder = os.path.join(work, "control")
    os.makedirs(os.path.join(folder, "src"))
    with open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8") as f:
        f.write('{"name":"control"}\n')
    with open(os.path.join(folder, "src", "Lib.antt"), "w", encoding="utf-8") as f:
        f.write("mod Wrong\nmod Imports\n")
    wrong = os.path.join(folder, "src", "Wrong.antt")
    with open(wrong, "w", encoding="utf-8") as f:
        f.write(WRONG_ON_PURPOSE)
    imports = os.path.join(folder, "src", "Imports.antt")
    with open(imports, "w", encoding="utf-8") as f:
        f.write(IMPORTS_THE_WRONG)
    return folder, wrong, imports


def lay_rattles_logic(work, tree, logic):
    """Rattle's logic as a project that can be checked over this tree. Its project file names antt's libraries as ../antt/…, so its texts are copied
    to a folder of their own beside a link "antt" to the tree. Gives the copy's folder."""
    if not os.path.isfile(os.path.join(logic, "antt-project.json")):
        raise CannotRun("%s has no antt-project.json" % logic)
    top = os.path.join(work, "rattle")
    for at, _, files in os.walk(logic):
        to = os.path.join(top, "logic", os.path.relpath(at, logic))
        os.makedirs(to, exist_ok=True)
        for file in files:
            if file == "antt-project.json" or file.endswith(".antt"):
                shutil.copyfile(os.path.join(at, file), os.path.join(to, file))
    os.symlink(tree, os.path.join(top, "antt"))
    return os.path.join(top, "logic")


def the_control_is_blamed(runs):
    """The control's runs: the wrong text at the default limits, and under a limit that bites beside the fault; for "fixtures", also the file that
    imports it. Raises unless this tool counts each as blamed."""
    for run in runs:
        if run.exit != 1 or not run.blamed():
            raise CannotRun(
                "the control failed: %s ended in %s with %d errors counted as blaming a text, so a clean sweep would say nothing"
                % (
                    run.name(),
                    "no time" if run.exit is None else "exit %d" % run.exit,
                    run.blamed(),
                )
            )
    if not runs[1].kinds["ResourceLimit"]:
        raise CannotRun(
            "the control failed: under --step-limit %s no ResourceLimit was counted in the text that is wrong on purpose"
            % CONTROL_STEPS
        )


def listed(names, most=12):
    names = list(names)
    if not names:
        return "none"
    more = "" if len(names) <= most else " and %d more" % (len(names) - most)
    return ", ".join(names[:most]) + more


def verdict(mode, swept, runs, ladders):
    """The word, the exit status and the counts of a sweep whose control held. swept: how many fixtures or projects; ladders: those that must have bitten."""
