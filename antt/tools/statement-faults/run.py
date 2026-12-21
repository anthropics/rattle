#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Plants faults in a copy of antt's elaborator and scores who sees each. README.md beside this file says what for.

usage: run.py --tree TREE --work DIR [--jobs N] [--target-dir DIR] [--antt PROGRAM] [--keep-build]
       run.py --self-test [--tree TREE]

TREE is an antt tree (the folder that holds Cargo.toml and crates/). It is only read.
Everything is written under DIR, and under --target-dir if that is given.
--antt PROGRAM skips the copy, the planting and the build, and runs PROGRAM: a program that an earlier run kept.
--self-test builds and runs nothing: it asks whether every fault still fits TREE and whether the table is whole.

Exit status: 0 GREEN, 1 RED, 2 LOUD, 3 COULD NOT RUN. The last line of standard output says which, in one line.
README.md explains the four words, the line and the files under DIR/out.
"""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
try:
    from . import faults
except ImportError:  # run by its path
    import faults

TABLE = os.path.join(HERE, "expected.tsv")
TEXTS = os.path.join(HERE, "texts")
SECONDS_A_RUN = 120
# Address space, not memory in use: antt reserves large arenas that it never touches.
BYTES_A_RUN = 30_000_000_000

ELABORATOR, QUESTION, ADMISSION = "elaborator", "question", "admission"
NOBODY, AS_CONTROL, ADMITTED, SKIPPED, BROKE = (
    "nobody",
    "as-control",
    "admitted",
    "skipped",
    "broke",
)
WITH_ITS_BLOCK, STOPPED = "with-its-block", "stopped"
SEEN = (ELABORATOR, QUESTION, ADMISSION)
NO_SWITCH = "-"


class CouldNotRun(Exception):
    pass


# ---------------------------------------------------------------- what the tree holds: faults, texts, the table


def fault_names():
    return [name for name, _, _ in faults.FAULTS]


def as_set(names):
    """A set of faults as the table spells it: in the order of faults.py, with commas."""
    order = fault_names()
    return ",".join(sorted(set(names), key=order.index)) or NO_SWITCH


def members(on):
    return [] if on == NO_SWITCH else on.split(",")


class Text:
    """A text under texts/: its short name (the file's name up to the first '-') and the two lists of its header."""

    def __init__(self, stem):
        self.stem, self.short = stem, stem.split("-")[0]
        self.body = open(os.path.join(TEXTS, stem + ".antt"), encoding="utf-8").read()
        self.watch, self.false = [], []
        for line in self.body.split("\n"):
            if line.startswith("-- WATCH:"):
                self.watch = line.split(":", 1)[1].split()
            if line.startswith("-- FALSE:"):
                self.false = line.split(":", 1)[1].split()


def read_texts():
    stems = sorted(f[: -len(".antt")] for f in os.listdir(TEXTS) if f.endswith(".antt"))
    return {t.short: t for t in map(Text, stems)}, len(stems)


class Table:
    """expected.tsv: floors and the control in its head, then a row for each set of faults and text."""

    def __init__(self, path):
        self.floors, self.control, self.rows, self.rest, self.wrong = (
            {},
            None,
            {},
            {},
            [],
        )
        for n, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
            words = line.split()
            if line.startswith("# floor ") and len(words) == 4 and words[3].isdigit():
                self.floors[words[2]] = int(words[3])
            elif line.startswith("# control ") and len(words) == 5:
                self.control = (words[2], words[3], words[4])
            elif line.startswith("#") or not line.strip():
                continue
            else:
                cells = line.split("\t")
                if len(cells) != 6:
                    self.wrong.append("line %d has %d cells, not 6" % (n, len(cells)))
                elif cells[1] == "*":
                    self.rest[cells[0]] = cells[2:]
                elif (cells[0], cells[1]) in self.rows:
                    self.wrong.append(
                        "line %d: a second row for %s@%s" % (n, cells[0], cells[1])
                    )
                else:
                    self.rows[(cells[0], cells[1])] = cells[2:]

    def expanded(self, texts):
        """Every row to run: the rows as written, and for a row whose text is '*' one for each text that the set has no row for."""
        rows = dict(self.rows)
        for short in texts:
            rows.setdefault((NO_SWITCH, short), ["?"] * 4)
        for on, cells in self.rest.items():
            for short in texts:
                rows.setdefault((on, short), cells)
        return rows


FLOOR, UNREADABLE, GAP = "below a floor", "cannot be read", "has a gap"


def whole(table, texts, how_many_files):
    """What is wrong with the faults, the texts and the table, read together: (how bad, what). Nothing is built or run for it.

    Below a floor, nothing is run and the word is RED. A table that cannot be read cannot be run. With a gap, all is run and the word is RED.
    """
    wrong = [(UNREADABLE, w) for w in table.wrong]
    known = fault_names()
    if len(known) != len(set(known)):
        wrong.append((UNREADABLE, "faults.py names a fault twice"))
    if len(texts) != how_many_files:
        wrong.append(
            (
                UNREADABLE,
                "two texts share a short name (the file's name up to the first '-')",
            )
        )
    for what, have in (
        ("faults", len(known)),
        ("texts", len(texts)),
        ("rows", len(table.rows)),
    ):
        if what not in table.floors:
            wrong.append(
                (UNREADABLE, "the table's head has no line '# floor %s N'" % what)
            )
        elif have < table.floors[what]:
            wrong.append(
                (
                    FLOOR,
                    "%d %s, and the table's floor is %d"
                    % (have, what, table.floors[what]),
                )
            )
    for on, short in list(table.rows) + [(on, None) for on in table.rest]:
        unknown = [f for f in members(on) if f not in known]
        for f in unknown:
            wrong.append(
                (
                    UNREADABLE,
                    "the table's set %s names %s, which is no fault of faults.py"
                    % (on, f),
                )
            )
        if not unknown and on != as_set(members(on)):
            wrong.append(
                (
                    UNREADABLE,
                    "the table's set %s is not in the order of faults.py: write %s"
                    % (on, as_set(members(on))),
                )
            )
        if short is not None and short not in texts:
            wrong.append(
                (
                    UNREADABLE,
                    "the table has a row for the text %s, and texts/ has none" % short,
                )
            )
    for short, t in texts.items():
        if not t.watch:
            wrong.append(
                (UNREADABLE, "the text %s has no line '-- WATCH: NAME'" % short)
            )
        if (NO_SWITCH, short) not in table.rows:
            wrong.append(
                (
                    GAP,
                    "the text %s has no row for the run without a switch (set '-')"
                    % short,
                )
            )
        for name in t.false:
            if not any(
                s == short and (name + "=" + ADMISSION) in cells[3].split()
                for (_, s), cells in table.rows.items()
            ):
                wrong.append(
                    (
                        GAP,
                        "in no row does the false statement %s of %s reach the kernel's admission"
                        % (name, short),
                    )
                )
    for f in known:
        if not any(
            f in members(on) and cells[1] != AS_CONTROL
            for (on, _), cells in table.rows.items()
        ):
            wrong.append((GAP, "the fault %s changes nothing in any row" % f))
    if table.control is None:
        wrong.append(
            (UNREADABLE, "the table's head has no line '# control SET TEXT WHO'")
        )
    elif table.control[:2] not in table.rows or table.control[2] not in SEEN:
        wrong.append(
            (UNREADABLE, "the control of the table's head names no row, or no guard")
        )
    elif table.rows[table.control[:2]][1] != table.control[2]:
        wrong.append(
            (
                GAP,
                "the control of the table's head and its row disagree on who sees the fault",
            )
        )
    return wrong


# ---------------------------------------------------------------- plant


def fits(tree):
    """The files of TREE with every fault planted, and the names of the faults of which some edit does not fit exactly once."""
    planted, misfits = {}, []
    for name, _, edits in faults.FAULTS + faults.TRACERS:
        for path, old, new in edits:
            try:
                now = (
                    planted.get(path)
                    or open(os.path.join(tree, path), encoding="utf-8").read()
                )
            except OSError:
                now = ""
            if now.count(old) != 1:
                misfits.append((name, path, now.count(old)))
            else:
                planted[path] = now.replace(old, new)
    try:
        helper = (
            planted.get(faults.HELPER_FILE)
            or open(os.path.join(tree, faults.HELPER_FILE), encoding="utf-8").read()
        )
        planted[faults.HELPER_FILE] = helper + faults.HELPER
    except OSError:
        misfits.append(("(the switch itself)", faults.HELPER_FILE, 0))
    return planted, misfits


def say_misfits(misfits):
    for name, path, times in misfits:
        print(
            "NOT PLANTED: %s: the text that its edit replaces stands %d times in %s, not once (tools/statement-faults/README.md, 'When a fault no longer fits')"
            % (name, times, path)
        )


def copy_plant_build(tree, work, target, jobs, score):
    score.reached = True
    planted, misfits = fits(tree)
    score.not_planted = list(dict.fromkeys(m[0] for m in misfits))
    if misfits:
        say_misfits(misfits)
        raise CouldNotRun("a fault could not be planted")
    copy = os.path.join(work, "tree")
    os.makedirs(copy)
    for f in ("Cargo.toml", "Cargo.lock"):
        shutil.copy(os.path.join(tree, f), copy)
    for d in ("crates", "kernels", "tools"):  # the workspace's members
        shutil.copytree(os.path.join(tree, d), os.path.join(copy, d))
    for path, text in planted.items():
        open(os.path.join(copy, path), "w", encoding="utf-8").write(text)
    env = dict(os.environ, CARGO_TARGET_DIR=target)
    env.pop(
        "CARGO_BUILD_BUILD_DIR", None
    )  # else part of the build would be written outside DIR
    log = os.path.join(work, "out", "build.log")
    with open(log, "wb") as out:
        built = subprocess.run(
            # --offline: the copy lies outside the checkout, whose .cargo/config.toml says where crates may be fetched from
            ["cargo", "build", "--locked", "--offline", "-p", "antt", "-j", str(jobs)],
            cwd=copy,
            env=env,
            stdout=out,
            stderr=subprocess.STDOUT,
        )
    if built.returncode != 0:
        raise CouldNotRun("the build failed (out/build.log)")
    kept = os.path.join(work, "antt-with-faults")
    shutil.copy(os.path.join(target, "debug", "antt"), kept)
    return kept


# ---------------------------------------------------------------- run


class Runs:
    """Runs of 'antt report', each made once and kept: (set, text) -> what the report said of each declaration."""

    def __init__(self, antt, work, texts, jobs):
        self.antt, self.texts, self.jobs, self.got = antt, texts, jobs, {}
        self.dir, self.reports = (
            os.path.join(work, "texts"),
            os.path.join(work, "out", "reports"),
        )
        os.makedirs(self.dir)
        os.makedirs(self.reports)
        prelude = open(os.path.join(TEXTS, "PRELUDE"), encoding="utf-8").read()
        for t in texts.values():
            open(os.path.join(self.dir, t.stem + ".antt"), "w", encoding="utf-8").write(
                prelude + "\n" + t.body
            )
        open(os.path.join(self.dir, "Lib.antt"), "w").write(
            "".join("mod %s\n" % t.stem for t in texts.values())
        )
        open(os.path.join(self.dir, "antt-project.json"), "w").write(
            '{"name": "t", "src": "."}\n'
        )

    def one(self, key):
        on, short = key
        env = dict(
            os.environ,
            ANTT_CACHE_DIR=os.path.join(self.dir, "cache-that-is-never-written"),
        )
        env.pop(faults.SWITCH, None)
        if on != NO_SWITCH:
            env[faults.SWITCH] = on
        try:
            ran = subprocess.run(
                [
                    "sh",
                    "-c",
                    'ulimit -v %d && exec "$@"' % (BYTES_A_RUN // 1024),
                    "sh",
                    self.antt,
                    "report",
                    "--no-cache",
                    self.texts[short].stem + ".antt",
                ],
                cwd=self.dir,
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=SECONDS_A_RUN,
            )
        except subprocess.TimeoutExpired:
            return {"exit": "timeout", "verdict": "no-report", "declarations": {}}
        open(os.path.join(self.reports, "%s@%s.json" % (on, short)), "wb").write(
            ran.stdout
        )
        try:
            report = json.loads(ran.stdout)
            declarations = {
                d["name"]: {
                    "status": d["status"],
                    "term": d.get("kernel"),
                    "errors": len(d["errors"]),
                    "from": d["span"]["bytes"][0],
                    "saw": None,
                }
                for d in report["declarations"]
            }
            # A tracer's line belongs to the last declaration that begins at or before its place or, if that one is not
            # refused, to the first refused one after it. A declaration's first line counts.
            in_order = sorted(declarations.values(), key=lambda d: d["from"])
            for what, place in re.findall(
                faults.SAW + r" (\S+) (\d+)", ran.stderr.decode(errors="replace")
            ):
                at = max(
                    [i for i, d in enumerate(in_order) if d["from"] <= int(place)],
                    default=0,
                )
                for d in in_order[at:]:
                    if refused(d):
                        d["saw"] = d["saw"] or what
