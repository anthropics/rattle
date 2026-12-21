#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Makes each clause of antt's accept fixtures a hole in turn, and compares two builds of antt on every such sketch.

README.md beside this file says what the tool is for, when to run it, and how to read its last line.

usage: sweep.py --base PROGRAM --head PROGRAM --work DIR [--tree TREE] [--jobs N] [--only GLOB] [--every K]
                [--text PATH]... [--timeout S] [--memory GB] [--words]
       sweep.py --cases

A sketch is a text with one clause's whole right-hand side replaced by the hole '?'.
Both programs run 'report --no-cache --allow-holes' on each sketch, and the two reports are compared.
TREE is an antt tree (the folder that holds Cargo.toml and fixtures/). It is only read.
Everything is written under DIR, which must lie outside TREE. A run first empties DIR/sketches and DIR/out.
--cases runs this tool's own cases, which need no antt.

Exit status: 0 SAME, 1 DIFFERS, 3 COULD NOT RUN. The last line of standard output says which, in one line.
It needs Python 3.10 or later.
"""

import argparse
import concurrent.futures
import contextlib
import fnmatch
import importlib
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback
import typing

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "paste-back"))
# how an antt text is read without antt: tokens, brackets, definitions and their clauses (no import statement can name a folder with a dash)
paste_back = importlib.import_module("paste_back")

FIXTURES = "fixtures/surface/accept"
# A whole sweep that makes fewer sketches than this did not see the fixtures: COULD NOT RUN.
FLOOR = 6000
# A sketch counts as dearer (or cheaper) if its steps are a tenth more (or less) and differ by at least SMALL.
TENTH, SMALL = 1.1, 1000
# The last line names at most this many sketches in one list. DIR/out/rows.tsv has them all.
NAMED = 12
SCRATCH_PROJECT = '{"name": "scratch", "src": "."}\n'

ALIKE, ENDS, GOALS, INTERNAL, BOTH_INTERNAL, BOTH_TIMED_OUT, BOTH_RAN_OUT, DEARER = (
    "alike",
    "verdict-or-status",
    "goals-or-obligations",
    "internal-on-the-head-alone",
    "internal-on-both",
    "timed-out-on-both",
    "out-of-memory-or-stack-on-both",
    "dearer",
)
TIMEOUT, NO_REPORT = "timeout", "no-report"
# What a report says where memory or the stack stopped a declaration: the error's 'limit' (the term arena is sized from
# the address space), and the verdict if nothing else is wrong with the text. Such a declaration's steps say only how far
# it got, which is not the same from run to run (README.md, 'The last line and the exit status').
RAN_OUT_LIMITS = ("memory", "term-arena", "stack")
RAN_OUT_VERDICTS = ("out-of-memory", "out-of-stack")


class CouldNotRun(Exception):
    pass


# ---------------------------------------------------------------- find the clauses and make the sketches


class Sketch(typing.NamedTuple):
    path: str  # the text that it was made from, below TREE
    name: str  # FILE:LINE, as the last line names it
    text: str
    alone: bool  # the text imports nothing but Prim, so it can be checked as a project of its own


def holes_of(source):
    """For each clause of the text: (the line on which it begins, the text with its right-hand side made a hole).

    None if the text's brackets do not pair up. README.md, 'How a clause is found', says what counts as a clause.
    """
    text = paste_back.Text(source)
    if text.pairs is None:
        return None
    found = []
    clauses = [c for c, _, _ in paste_back.every_clause(paste_back.outline(text))]
    for clause in sorted(clauses, key=lambda c: c.lo):
        if clause.equals + 1 >= clause.body_end:
            continue
        first, last = text.toks[clause.equals + 1], text.toks[clause.body_end - 1]
        if first is last and first.text.startswith("?"):
            continue  # a hole already: the sketch would be the text itself
        line = text.toks[clause.lo].line + 1  # (no two clauses begin on one line)
        found.append((line, source[: first.start] + "?" + source[last.end :]))
    return found


def imports_nothing(source):
    """Whether no 'use', 'from' or 'mod' line of the text names something other than Prim. (A line 'mod M … where' counts, since the file must then be called M.)"""
    text = paste_back.Text(source)
    toks = text.toks
    for k, t in enumerate(toks):
        if t.first:
            after = (j for j in range(k + 1, len(toks)) if toks[j].first and toks[j].column <= t.column)  # fmt: skip
            hi = next(after, len(toks))
            head = paste_back.past_marks(toks, k, hi)
            if paste_back.first_word(text, head, hi) in ("use", "mod") and not any(
                it.text.split(".")[0] == "Prim" for it in toks[head + 1 : head + 2]
            ):
                return False
    return True


def texts_under(tree, only, more):
    """The texts to sweep, as paths below TREE: the accept fixtures and those given by name, less what --only leaves out."""
    found = []
    for folder, _, names in os.walk(os.path.join(tree, FIXTURES)):
        found += [
            os.path.relpath(os.path.join(folder, n), tree)
            for n in names
            if n.endswith(".antt") and not n.endswith(".core.antt")
        ]
    for path in more:
        below = os.path.normpath(path)
        if os.path.isabs(below) or below.split(os.sep)[0] == os.pardir:
            raise CouldNotRun("--text %s: give its path below TREE" % path)
        if not os.path.isfile(os.path.join(tree, path)):
            raise CouldNotRun("--text %s: TREE has no such file" % path)
    found = sorted(set(found) | {os.path.normpath(p) for p in more})
    return [p for p in found if only is None or fnmatch.fnmatch(p, only)]


def short(path):
    """A text's name in the last line: its path below the accept fixtures, or below TREE, without '.antt'."""
    below = path[len(FIXTURES) + 1 :] if path.startswith(FIXTURES + os.sep) else path
    return below[: -len(".antt")]


def sketches_of(tree, paths):
    """Every sketch of the texts, and the texts that could not be read."""
    made, unread = [], []
    for path in paths:
        source = open(os.path.join(tree, path), encoding="utf-8").read()
        holes = holes_of(source)
        if holes is None:
            unread.append(path)
            continue
        alone = imports_nothing(source)
        made += [
            Sketch(path, "%s:%d" % (short(path), line), text, alone)
            for line, text in holes
        ]
    return made, unread


# ---------------------------------------------------------------- lay a sketch out as a project, and run a program on it


def project_of(tree, path):
    at = os.path.dirname(path)
    while not os.path.exists(os.path.join(tree, at, "antt-project.json")):
        if at in ("", "."):
            raise CouldNotRun("no antt-project.json stands above %s, below TREE" % path)
        at = os.path.dirname(at) or "."
    return at


def lay_out(tree, sketch, folder):
    """Writes the sketch into the folder as a project that antt can check, and returns the file to name to antt.

    A text that imports nothing becomes Lib.antt of a project of its own. Any other text is replaced in a copy of its
    project, which shares the tree's files by hard links, so the new text is put in the old one's place, never written into it.
    """
    os.makedirs(folder)
    if sketch.alone:
        open(os.path.join(folder, "Lib.antt"), "w", encoding="utf-8").write(sketch.text)
        open(os.path.join(folder, "antt-project.json"), "w").write(SCRATCH_PROJECT)
        return "Lib.antt"
    project = project_of(tree, sketch.path)
    need = {
        *paste_back.projects_of(tree, project),
        *paste_back.library_folders(tree, project),
    }
    if any(
        os.path.isabs(f) or f in ("", os.curdir) or f.split(os.sep)[0] == os.pardir
        for f in need
    ):
        # (joined to the sketch's folder, a path out of TREE would lead out of DIR, and the copy would be made over its own
        # source; a copy of TREE itself would stand beside the reports, which would then be written through its hard links)
        raise CouldNotRun(
            "a library of %s's project lies outside TREE, or is TREE itself"
            % sketch.path
        )
    for f in sorted(need):
        if not any(other != f and paste_back.inside(other, f) for other in need):
            paste_back.linked_copy(
                os.path.join(tree, f), os.path.normpath(os.path.join(folder, f))
            )
    target = os.path.join(folder, sketch.path)
    if not os.path.realpath(os.path.dirname(target)).startswith(
        os.path.realpath(folder) + os.sep
    ):
        # (the copy keeps a symbolic link as a link, and os.replace would put the sketch in the place of the file it leads to)
        raise CouldNotRun(
            "%s lies behind a symbolic link: give its real path below TREE"
            % sketch.path
        )
    new = os.path.join(folder, "the-sketch")
    open(new, "w", encoding="utf-8").write(sketch.text)
    os.replace(new, target)
    return sketch.path


def run(program, folder, file, seconds, gigabytes):
    """One run of 'PROGRAM report': (exit status or TIMEOUT, standard output, standard error, seconds)."""
    began = time.monotonic()
    child = subprocess.Popen(
        [
            "sh",
            "-c",
            'ulimit -v %d && exec "$@"' % (gigabytes * 10**9 // 1024),
            "sh",
            program,
            "report",
            "--no-cache",
            "--allow-holes",
            file,
        ],
        cwd=folder,
        env=dict(
            os.environ, ANTT_CACHE_DIR=os.path.join(folder, "no-cache-is-written")
        ),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,  # so that a run that is out of time can be ended with all that it started
    )
    try:
        out, err = child.communicate(timeout=seconds)
        status = child.returncode
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(child.pid, signal.SIGKILL)
        out, err = child.communicate()
        status = TIMEOUT
    return status, out, err, time.monotonic() - began


class Seen(typing.NamedTuple):
    """What one run showed, as far as two runs are compared."""

    exit: object
    verdict: str
    # for each declaration: (name, status, how many goals, its errors' kinds, its goals and obligations as text, how many obligations)
    rows: list
    internal: list  # the signs of a fault of antt's own
    elaboration: int
    kernel: int
    ran_out: bool  # memory or stack stopped some declaration


def read(status, out, err):
    """A run as a Seen. A run without a report that can be read has the verdict NO_REPORT and no rows."""
    internal = []
    if b"panicked at" in out + err:
        internal.append("panic")
    if isinstance(status, int) and status < 0:
        internal.append("signal-%d" % -status)
    try:
        report = json.loads(out)
        verdict = report["verdict"]
        rows = [
            (
                d["name"],
                d["status"],
                len(d["goals"]),
                # (a ResourceLimit with the limit that raised it, as in 'ResourceLimit:memory')
                sorted(
                    str(e["kind"]) + (":%s" % e["limit"] if "limit" in e else "")
                    for e in d["errors"]
                ),
                json.dumps(
                    [d["goals"], d["obligations"]], sort_keys=True, ensure_ascii=False
                ),
                # (an obligation that hangs on a hole stands with that hole's goal, under 'decides')
                len(d["obligations"])
                + sum(len(g.get("decides", [])) for g in d["goals"]),
            )
            for d in report["declarations"]
        ]
        steps = [d["steps"] for d in report["declarations"]]
        notes = [n for d in report["declarations"] for n in d["notes"]]
        ran_out = verdict in RAN_OUT_VERDICTS or any(
            e.get("limit") in RAN_OUT_LIMITS
            for d in report["declarations"]
            for e in d["errors"]
        )
    except (ValueError, KeyError, TypeError):
        if status != TIMEOUT:
            internal.append(NO_REPORT)
        return Seen(status, NO_REPORT, [], internal, 0, 0, False)
    if verdict == "rejected:elaborator-bug":
        internal.append("elaborator-bug")
    if any(n.get("kind") == "internal" for n in notes):
        internal.append("internal-note")
    return Seen(
        status,
        verdict,
        rows,
        internal,
        sum(s["elaboration"] for s in steps),
        sum(s["kernel"] for s in steps),
        ran_out,
    )


# ---------------------------------------------------------------- judge


def judge(base, head, words):
    """How the head's run differs from the base's: (the classes that apply, what differs in words). No class: they are alike.

    Steps are not judged here: Score.add() does that, for the sketches that end in one verdict on both sides.
    """
    if base.exit == head.exit == TIMEOUT:
        return [BOTH_TIMED_OUT], []
    ends, goals = [], []
    if base.exit != head.exit:
        ends.append("exit %s>%s" % (base.exit, head.exit))
    if base.verdict != head.verdict:
        ends.append("verdict %s>%s" % (base.verdict, head.verdict))
    if [r[0] for r in base.rows] != [r[0] for r in head.rows]:
        ends.append("other declarations")
    else:
        for b, h in zip(base.rows, head.rows, strict=True):
            if b[1] != h[1]:
                ends.append("%s: status %s>%s" % (b[0], b[1], h[1]))
            if b[3] != h[3]:
                ends.append(
                    "%s: errors %s>%s"
                    % (b[0], ",".join(b[3]) or "none", ",".join(h[3]) or "none")
                )
            if b[2] != h[2]:
                goals.append("%s: goals %d>%d" % (b[0], b[2], h[2]))
            if b[5] != h[5]:
                goals.append("%s: obligations %d>%d" % (b[0], b[5], h[5]))
            if words and (b[2], b[5]) == (h[2], h[5]) and b[4] != h[4]:
                goals.append("%s: a goal's or an obligation's words" % b[0])
    alone = head.internal if not base.internal else []
    both = (
        [
            "on both: base %s, head %s"
            % tuple("+".join(s.internal) for s in (base, head))
        ]
        if base.internal and head.internal
        else []
    )
    ran_out = ["on both: out of memory or stack"] * (base.ran_out and head.ran_out)
    classes = (
        [ENDS] * bool(ends)
        + [GOALS] * bool(goals)
        + [INTERNAL] * bool(alone)
        + [BOTH_INTERNAL] * bool(both)
        + [BOTH_RAN_OUT] * bool(ran_out)
    )
    return classes, ends + goals + ["head: " + sign for sign in alone] + both + ran_out


class Score:
    """What a run found, as far as it got: the last line and the exit status are made from it."""

    def __init__(self):
        self.texts, self.sketches, self.alike, self.why = 0, 0, 0, ""
        self.listed, self.unread = 0, []  # the texts looked at; those not read
        self.by = {
            c: []
            for c in (
                ENDS,
                GOALS,
                INTERNAL,
                BOTH_INTERNAL,
                BOTH_TIMED_OUT,
                BOTH_RAN_OUT,
            )
        }
        self.base_steps, self.head_steps, self.compared = 0, 0, 0
        self.dearer, self.cheaper = [], 0  # dearer: (ratio, name, base, head)
        self.base_goals = 0  # every sketch holds a hole, so antt shows a goal in it

    def add(self, name, base, head, classes):
        """Counts one sketch, and returns its classes with DEARER added if its steps rose."""
        self.sketches += 1
        self.base_goals += any(r[2] for r in base.rows)
        for c in classes:
            self.by[c].append(name)
        if base.verdict == head.verdict != NO_REPORT and not (
            base.ran_out or head.ran_out
        ):
            b, h = base.elaboration + base.kernel, head.elaboration + head.kernel
            self.base_steps, self.head_steps = self.base_steps + b, self.head_steps + h
            self.compared += 1
            if h - b >= SMALL and h >= TENTH * b:
                self.dearer.append((h / max(b, 1), name, b, h))
                classes = classes + [DEARER]
            self.cheaper += b - h >= SMALL and b >= TENTH * h
        self.alike += not classes
        return classes

    def word(self):
        if self.why:
            return "COULD NOT RUN", 3
        if self.by[ENDS] or self.by[GOALS] or self.by[INTERNAL] or self.dearer:
            return "DIFFERS", 1
        return "SAME", 0

    def line(self):
        def listed(names):
            more = " and %d more" % (len(names) - NAMED) if len(names) > NAMED else ""
            return "%d (%s%s)" % (len(names), " ".join(names[:NAMED]) or "none", more)

        worst = max(self.dearer, default=None)
        return (
            "SKETCH-SWEEP %s: %stexts %d of %d; not read %s; sketches %d; the base shows a goal in %d; alike %d; "
            "verdict or status differs %s; goals or obligations differ %s; "
            "internal errors or panics on the head alone %s; internal errors or panics on both %s; timed out on both %s; "
            "out of memory or stack on both %s; "
            "steps, on the %d sketches with one verdict on both builds and neither out of memory or stack: "
            "base %d, head %d (x%.3f); "
            "up by x%s or more %d, the worst %s; down by as much %d"
        ) % (
            self.word()[0],
            self.why + "; " if self.why else "",
            self.texts,
            self.listed,
            listed(self.unread),
            self.sketches,
            self.base_goals,
            self.alike,
            listed(self.by[ENDS]),
            listed(self.by[GOALS]),
            listed(self.by[INTERNAL]),
            listed(self.by[BOTH_INTERNAL]),
            listed(self.by[BOTH_TIMED_OUT]),
            listed(self.by[BOTH_RAN_OUT]),
            self.compared,
            self.base_steps,
            self.head_steps,
            self.head_steps / self.base_steps if self.base_steps else 1.0,
            TENTH,
            len(self.dearer),
            "x%.2f (%s)" % worst[:2] if worst else "none",
            self.cheaper,
        )


# ---------------------------------------------------------------- a whole sweep

HEADINGS = (
    "sketch\ttext\tclasses\texit base\texit head\tverdict base\tverdict head\telaboration base\tkernel base\t"
    "elaboration head\tkernel head\tseconds base\tseconds head\twhat differs\n"
)


def folder_name(sketch):
    return sketch.name.replace(os.sep, "__")


def one(a, sketch):
    """Both programs on one sketch: what each showed, the classes, and what differs. The folder stays for sweep() to keep or remove."""
    folder = os.path.join(a.work, "sketches", folder_name(sketch))
    file = lay_out(a.tree, sketch, folder)
    seen, seconds = [], []
    for side, program in (("base", a.base), ("head", a.head)):
        status, out, err, took = run(program, folder, file, a.timeout, a.memory)
        open(os.path.join(folder, side + ".json"), "wb").write(out)
        open(os.path.join(folder, side + ".stderr"), "wb").write(err)
        seen.append(read(status, out, err))
        seconds.append(took)
    return seen, seconds, judge(seen[0], seen[1], a.words)


def ending_early(pool, work, jobs):
    """pool.map(work, jobs), but after a failure the jobs that have not begun are dropped, not run to no purpose."""
    try:
        yield from pool.map(work, jobs)
    except BaseException:
        pool.shutdown(wait=False, cancel_futures=True)
        raise


def sweep(a, score):
    for side, program in (("--base", a.base), ("--head", a.head)):
        if not (os.path.isfile(program) and os.access(program, os.X_OK)):
            raise CouldNotRun("%s %s is no program that can be run" % (side, program))
    paths = texts_under(a.tree, a.only, a.text)
    sketches, unread = sketches_of(a.tree, paths)
    score.listed, score.unread = len(paths), [short(p) for p in unread]
    whole = a.only is None and a.every == 1
    sketches = sketches[:: a.every]
    score.texts = len({s.path for s in sketches})
    if whole and len(sketches) < FLOOR:
        raise CouldNotRun(
            "only %d sketches were made; a whole sweep needs %d (README, The controls)"
            % (len(sketches), FLOOR)
        )
    if not sketches:
        raise CouldNotRun("no sketch was made: the texts that are left have no clause")
    # Only now: a run that cannot begin, as after a mistyped --head, leaves the last run's rows and folders as they were.
    for made in ("sketches", "out"):
        shutil.rmtree(os.path.join(a.work, made), ignore_errors=True)
    kept = os.path.join(a.work, "out", "differs")
    os.makedirs(kept)
    os.makedirs(os.path.join(a.work, "sketches"))
    print(
        "sketch-sweep: %d sketches of %d texts" % (len(sketches), score.texts),
        flush=True,
    )
    with (
        open(os.path.join(a.work, "out", "rows.tsv"), "w", encoding="utf-8") as rows,
        concurrent.futures.ThreadPoolExecutor(a.jobs) as pool,
    ):
        rows.write(HEADINGS)
        for sketch, ((base, head), seconds, (classes, what)) in zip(
            sketches, ending_early(pool, lambda s: one(a, s), sketches), strict=True
        ):
            classes = score.add(sketch.name, base, head, classes)
            cells = [
                sketch.name,
                sketch.path,
                ",".join(classes) or ALIKE,
                base.exit,
                head.exit,
                base.verdict,
                head.verdict,
                base.elaboration,
                base.kernel,
                head.elaboration,
                head.kernel,
                "%.1f" % seconds[0],
                "%.1f" % seconds[1],
                "; ".join(what) or "-",
            ]
            rows.write("\t".join(str(c) for c in cells) + "\n")
            folder = os.path.join(a.work, "sketches", folder_name(sketch))
            if classes:
                os.replace(folder, os.path.join(kept, folder_name(sketch)))
            else:
                shutil.rmtree(folder)
            if score.sketches % 500 == 0:
                print(
                    "sketch-sweep: %d of %d" % (score.sketches, len(sketches)),
                    flush=True,
                )
    if score.base_goals * 10 < score.sketches * 9:
        raise CouldNotRun(
            "the base showed a goal in only %d of %d sketches: is it antt?"
            % (score.base_goals, score.sketches)
        )


# ---------------------------------------------------------------- this tool's own cases

CASE = """-- a comment: f x = y
data ℕ : Type where
  zero : ℕ
  suc : ℕ → ℕ

record P : Type where
  a : ℕ

add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n =
  suc
    (add m n)

pub abbrev two : ℕ
two = suc (suc zero)

g : ℕ → ℕ
g n = h n
  where
    h : ℕ → ℕ
    h k = elim k [ zero ↦ zero | suc m ↦ m ]

open-one : ℕ
open-one = ?

named : ℕ
named = ?later

mutual
  e : ℕ → ℕ
  e n = o n
  o : ℕ → ℕ
  o n = e n

bare = zero
"""

# A stand-in for antt. It reports one declaration, and ends otherwise where the hole stands on a line that its name lists:
# antt-flip-10 gives the verdict step-limit for a hole on line 10, antt-dear-12 ten times the steps, antt-panic-16 a panic,
# antt-owes-19 three obligations, antt-short-10 the verdict out-of-memory, antt-silent-10 no report, antt-blind-all a report
# without declarations for every hole.
STAND_IN = """#!/usr/bin/env python3
import json, os, sys
lines = open(sys.argv[-1], encoding="utf-8").read().split("\\n")
hole = str(1 + [n for n, l in enumerate(lines) if l.endswith("= ?") or l == "  ?"][0])
words = os.path.basename(sys.argv[0]).split("-")
on = {what for what, line in zip(words[1::2], words[2::2]) if line in (hole, "all")}
if "silent" in on:
    sys.exit(0)
if "blind" in on:
    print(json.dumps({"verdict": "no-module", "declarations": []}))
    sys.exit(3)
if "panic" in on:
    print("thread 'main' panicked at somewhere", file=sys.stderr)
steps = {"elaboration": 40000 if "dear" in on else 4000, "kernel": 100}
owed = [{"type": "U"}] * 3 if "owes" in on else []
d = {"name": "f", "status": "has-holes", "goals": [{"type": "T"}], "obligations": owed, "errors": [], "notes": [], "steps": steps}
verdict = "step-limit" if "flip" in on else "out-of-memory" if "short" in on else "accepted:with-holes"
print(json.dumps({"verdict": verdict, "declarations": [d]}))
sys.exit(3 if on & {"flip", "short"} else 0)
"""


def fake(verdict="accepted:with-holes", exit=0, err=b"", **declarations):
    """A run as read() sees it. A declaration is given as NAME=(status, goals, error kinds, notes, elaboration steps).

    A sixth part, if there is one, lists its obligations. A goal given as a pair has the second part under 'decides'.
    An error kind given as 'ResourceLimit:memory' has the part after the colon as its 'limit'.
    """
    rows = [
        {
            "name": name,
            "status": status,
            "goals": [
                {"type": g} if isinstance(g, str) else {"type": g[0], "decides": g[1]}
                for g in goals
            ],
            "obligations": [{"type": o} for o in owed for o in o],
            "errors": [
                dict(zip(("kind", "limit"), k.split(":"), strict=False)) for k in kinds
            ],
            "notes": notes,
            "steps": {"elaboration": steps, "kernel": 10},
        }
        for name, (status, goals, kinds, notes, steps, *owed) in declarations.items()
    ]
    report = json.dumps({"verdict": verdict, "declarations": rows})
    return read(exit, report.encode(), err)


def called(arguments):
    """main() on these arguments: (exit status, the last line of what it printed)."""
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        try:
            status = main(arguments)
        except SystemExit as e:
            status = e.code
    return status, printed.getvalue().rstrip("\n").split("\n")[-1]


def cases():
    wrong = []

    def expect(what, ok):
        if not ok:
            wrong.append(what)

    holes = dict(holes_of(CASE))
    expect(
        "a clause is found under its signature: in the file, in a where block and in a mutual block; "
        "not in a comment, a data type or a record, not where a hole stands already, and not without a signature",
        list(holes) == [10, 11, 16, 19, 22, 32, 34],
    )
    expect(
        "one clause alone is made a hole",
        all(t.count("= ?\n") + t.count("=\n  ?\n") == 2 for t in holes.values()),
    )
    expect(
        "a right-hand side of several lines goes as a whole",
        "add (suc m) n =\n  ?\n\npub abbrev" in holes[11],
    )
    expect(
        "a where block stays under the hole",
        "g n = ?\n  where\n    h : ℕ → ℕ\n    h k = elim" in holes[19],
    )
    expect("an elim's cases are no clauses", "    h k = ?\n\nopen-one" in holes[22])
    expect(
        "brackets that do not pair up: the text is not read",
        holes_of("f : A\nf = (a\n") is None,
    )
    expect(
        "a text that imports only Prim stands alone",
        imports_nothing("use Prim.{rw as r}\nf : A\n-- use lib.B\n")
        and not imports_nothing("pub use lib.B\n")
        and not imports_nothing("mod B\n"),
    )
    expect(
        "so does one that says so by a from line, or has a mod _ block or a name from",
        imports_nothing("from Prim use\n    rw as r\nmod _ (x : A) where\n  from : A\n")
        and not imports_nothing("unfoldable pub from lib.B t\n    use c\n")
        and not imports_nothing("mod _ (x : A) where\n  from lib.B x use c\n")
        and not imports_nothing("mod B {ℓ} where\n"),
    )
    expect(
