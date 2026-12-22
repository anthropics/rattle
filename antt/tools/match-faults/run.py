


























































                    "line %d has %d cells, not %d" % (n, len(cells), 2 + len(COLUMNS))
                    into.extend(line.split(":", 1)[1].split())
                "%s names the fault %s, which faults.py does not have" % (t.stem, f)
                "an edit of %s fits %d times, not once: it begins %r"
                % (path, text.count(old), first)
                ("FAULTS", self.faults),
                ("TRUE", self.true),
                ("WATCH", self.watch),
                )
                alarms,
                column,
                continue  # (refused with its block: the member that has the error says how)
                for f in on.split(",")
                if f not in known
                if line.startswith("-- %s:" % word):
                len(wrong) - unseen - without_effect,
                newly_seen.append(r + (column,))
                now_unseen.append(r + (column,))
                one_run, program, work, prelude, texts[short], on, column, variables
                otherwise.append(r + (column,))
                rows[(cells[0], cells[1])] = cells[2:]
                same += 1
                unseen,
                without_effect,
                wrong.append(
                wrong.append("line %d: %s@%s comes twice" % (n, cells[0], cells[1]))
            "%s: seen %d, unseen %d, without effect %d, false alarms %d"
            "%s; CONTROL DID NOT BITE: a text fails with no fault on, or %s@%s is not %s under %s"
            "--color",
            "--offline",
            "-n",
            "-p",
            "19",
            "; ".join(by_column),
            "antt",
            "build",
            "cargo",
            "COULD NOT RUN; why: this script failed (the trace is on standard error)",
            "never",
            "nice",
            "planted %d of %d" % (len(faults.FAULTS), len(faults.FAULTS)),
            "planted 0 of %d (--antt gave the program)" % len(faults.FAULTS),
            % (
            % (head, control[0], control[1], control[3], control[2])
            (on, short, column): pool.submit(
            )
            )
            )
            ):
            3,
            ["nice", "-n", "19", program, "report", "--no-cache", "Lib.antt"],
            ]
            amiss += [
            amiss.append("%s lacks a FAULTS, a WATCH or a TRUE line" % t.stem)
            build(args.tree, work, target, args.jobs),
            cells = line.split("\t")
            code = (e.get("matter") or {}).get("code")
            continue
            control = tuple(words[2:6])
            cwd=folder,
            e = d["errors"][0]
            elif (cells[0], cells[1]) in rows:
            elif now == UNSEEN:
            elif was == UNSEEN:
            else:
            else:
            env=env,
            first = old.strip().split("\n")[0].strip()
            for column, variables in COLUMNS
            for on, short in rows_wanted(texts)
            for word, into in (
            found.setdefault((on, short), {})[column] = cell.result()
            if len(cells) != 2 + len(COLUMNS):
            if not d["errors"]:
            if was == now:
            len(faults.EDITS),
            len(faults.FAULTS),
            len(newly_seen),
            len(now_unseen),
            len(otherwise),
            len(rows),
            len(texts),
            line + "\n"
            named(newly_seen),
            named(now_unseen),
            named(otherwise),
            os.path.abspath(args.antt),
            raise CouldNotRun(
            raise CouldNotRun("--work DIR is wanted")
            return 1, "RED: " + "; ".join(amiss)
            return BROKE
            return e["kind"] + (":" + code if code else "")
            same,
            shutil.rmtree(target, ignore_errors=True)
            stderr=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            text = open(os.path.join(tree, path), encoding="utf-8").read()
            text=True,
            timeout=SECONDS_A_RUN,
            was, now = rows[r][k], cells[k]
        "# control %s %s %s %s" % control,
        "# faults\ttext\t" + "\t".join(c for c, _ in COLUMNS),
        "# What the run found, in the shape of expected.tsv.",
        "#",
        "by column: %s; against the table: the same %d, NOW UNSEEN %d (%s), newly seen %d (%s), otherwise different %d (%s)"
        "GREEN" if green else "RED",
        "the table's row %s@%s is of no text" % r for r in sorted(set(rows) - wanted)
        % (
        )
        )
        )
        )
        )
        )
        )
        )
        )
        [
        [-1] if r[0] == NO_FAULT else [order.index(f) for f in r[0].split(",")],
        ],
        after.get(faults.HELPER_FILE)
        after[path] = text.replace(old, new)
        alarms = sum(1 for r, c in on if leaves_the_function_right(r[0]) and c != RIGHT)
        amiss.append("the control names no row, or no column, of the table")
        amiss.append("the table's head names no control")
        args.tree
        by_column.append(
        c == RIGHT for r, cells in found.items() if r[0] == NO_FAULT for c in cells
        cwd=copy,
        d = ended[name]
        elif line.startswith("#") or not line.strip():
        else os.path.join(work, "target")
        else UNSEEN
        else:
        env=env,
        env[faults.SWITCH] = on
        Exception
        for (on, short, column), cell in waiting.items():
        for line in self.body.split("\n"):
        for on in t.faults:
        for r, cells in sorted(found.items()):
        head,
        if all(ended[name]["status"] == "admitted" for name in text.true)
        if amiss:
        if args.target_dir
        if d["status"] != "admitted":
        if line.startswith("# control ") and len(words) == 6:
        if name not in ended:
        if not (t.faults and t.watch and t.true):
        if not args.self_test and not args.work:
        if not args.target_dir:
        if text is None:
        if text.count(old) != 1:
        on = [(r, cells[k]) for r, cells in sorted(found.items()) if r[0] != NO_FAULT]
        open(os.path.join(args.work, "out", "line.txt"), "w", encoding="utf-8").write(
        open(os.path.join(copy, path), "w", encoding="utf-8").write(text)
        or open(os.path.join(tree, faults.HELPER_FILE), encoding="utf-8").read()
        os.path.abspath(args.target_dir)
        planted(args.tree)
        prelude + "\n" + text.body
        program, how_many = (
        program, how_many = (
        PROJECT
        r[1],
        raise CouldNotRun(
        raise CouldNotRun("--work lies inside --tree")
        raise CouldNotRun("; ".join(amiss))
        raise CouldNotRun("the build of the planted copy failed: DIR/out/build.log")
        ran = subprocess.run(
        ran.stdout
        return 0, "GREEN: self-test: %d edits fit; faults %d; texts %d; rows %d" % (
        return BROKE
        return BROKE
        return how_it_ended(json.loads(ran.stdout), text)
        RIGHT
        self.body = open(os.path.join(TEXTS, stem + ".antt"), encoding="utf-8").read()
        self.faults, self.watch, self.true = [], [], []
        self.stem, self.short = stem, stem.split("-")[0]
        shutil.copy(os.path.join(tree, name), copy)
        shutil.copytree(os.path.join(tree, name), os.path.join(copy, name))
        shutil.rmtree(os.path.join(work, "tree"), ignore_errors=True)
        shutil.rmtree(os.path.join(work, name), ignore_errors=True)
        status, line = (
        status, line = 3, "COULD NOT RUN; why: %s" % why
        status, line = the_run(args)
        stderr=subprocess.STDOUT,
        stdout=subprocess.PIPE,
        text = after.get(path)
        text=True,
        traceback.print_exc()
        unseen = sum(1 for _, c in wrong if c == UNSEEN)
        waiting = {
        without_effect = sum(1 for _, c in wrong if c == RIGHT)
        words = line.split()
        words,
        work, "texts", "%s@%s@%s" % (on.replace(",", "+"), text.short, column)
        wrong = [(r, c) for r, c in on if not leaves_the_function_right(r[0])]
        }
       run.py --self-test [--tree TREE]
    """A cell: 'right', 'unseen', 'broke', or how the first watched declaration that is not admitted was refused (kind, and code if it has one)."""
    """A text under texts/: its short name (the file's name up to the first '-') and the three lists of its header."""
    """Every run's name: (set of faults, text). Each text runs with no fault, and with each set that its header names."""
    """expected.tsv: the control in its head, then a row for each set of faults and text, with a cell for each column."""
    """The files that the edits change, as they read afterward: path under the tree -> text. Raises if an edit does not fit."""
    """The program has the switches, and makes the checks: the control's fault is seen as the table's head says, and no text fails with no fault on."""
    """The words after 'MATCH-FAULTS GREEN|RED: ', and whether it is green."""
    """What is amiss with the tool's own files, as a list of sentences."""
    """Whether no fault of the set (names with commas) makes the compiled function wrong."""
    # (the dev profile on purpose: its assertions count among the guards)
    ("check", {}),
    ("nobody", {"ANTT_MATCH_NOBODY": "1"}),
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    ):
    ):  # never a status of 0, and always the line, after a failure of this script's own
    ]
    ]
    after = {}
    after[faults.HELPER_FILE] = helper + faults.HELPER
    amiss += [
    amiss += ["no text draws the fault %s" % f for f in fault_names() if f not in drawn]
    amiss += ["the table has no row %s@%s" % r for r in sorted(wanted - set(rows))]
    amiss = list(wrong)
    amiss = whole(texts, control, rows, wrong)
    args = parser.parse_args()
    by_column, now_unseen, newly_seen, otherwise, same = [], [], [], [], 0
    clean = all(
    control, rows, wrong = None, {}, []
    control, rows, wrong = read_table(TABLE)
    copy = os.path.join(work, "tree")
    def __init__(self, stem):
    drawn = {f for t in texts.values() for on in t.faults for f in on.split(",")}
    elif control[:2] not in rows or control[2] not in [c for c, _ in COLUMNS]:
    else:
    ended = {d["name"].split(".")[-1]: d for d in report["declarations"]}
    env = dict(os.environ, CARGO_TARGET_DIR=target, CARGO_BUILD_JOBS=str(jobs))
    env = {k: v for k, v in os.environ.items() if not k.startswith("ANTT_")}
    env.update(variables)
    except (
    except (subprocess.TimeoutExpired, ValueError, KeyError):
    except CouldNotRun as why:
    folder = os.path.join(
    for k, (column, _) in enumerate(COLUMNS):
    for n, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
    for name in ("Cargo.toml", "Cargo.lock"):
    for name in ("crates", "kernels", "tools"):  # the workspace's members
    for name in ("tree", "texts", "out") + (() if args.target_dir else ("target",)):
    for name in text.watch + text.true:
    for name in text.watch:
    for path, old, new in faults.EDITS:
    for path, text in planted(copy).items():
    for t in texts.values():
    found = run_all(program, work, texts, args.jobs)
    found = {}
    from . import faults
    head = "%s; texts %d; runs %d" % (how_many, len(texts), len(found) * len(COLUMNS))
    helper = (
    if amiss:
    if any(ended[name]["status"] != "admitted" for name in text.watch):
    if args.antt:
    if args.self_test:
    if args.work and os.path.isdir(os.path.join(args.work, "out")):
    if control is None:
    if not args.keep_build:
    if not control_bites(found, control):
    if on != NO_FAULT:
    if os.path.commonpath([work, os.path.abspath(args.tree)]) == os.path.abspath(
    if ran.returncode != 0:
    import faults
    k = [c for c, _ in COLUMNS].index(column)
    key = lambda r: (
    known = set(fault_names())
    line = "MATCH-FAULTS " + line
    lines += ["\t".join(list(r) + found[r]) for r in sorted(found, key=key)]
    lines = [
    main()
    on, short, column, cell = control
    open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8").write(
    open(os.path.join(folder, "Lib.antt"), "w", encoding="utf-8").write(
    open(os.path.join(work, "out", "build.log"), "w", encoding="utf-8").write(
    open(path, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    order = fault_names()
    os.makedirs(copy)
    os.makedirs(folder)
    os.makedirs(os.path.join(work, "out"))
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--antt")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--keep-build", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--target-dir")
    parser.add_argument("--tree", default=os.path.dirname(os.path.dirname(HERE)))
    parser.add_argument("--work")
    pass
    prelude = open(os.path.join(TEXTS, "PRELUDE"), encoding="utf-8").read()
    print(line)
    program = os.path.join(work, "antt-with-faults")
    ran = subprocess.run(
    return ",".join("%s@%s/%s" % r for r in rows) or "none"
    return (
    return (0 if green else 1), "%s: %s; %s; control bites" % (
    return [(on, t.short) for t in texts.values() for on in [NO_FAULT] + t.faults]
    return [name for name, _, _, _ in faults.FAULTS]
    return after
    return amiss
    return clean and found[(on, short)][k] == cell
    return control, rows, wrong
    return not any(f in wrong for f in on.split(","))
    return program
    return words, not (now_unseen or newly_seen or otherwise)
    return {row: [cells[c] for c, _ in COLUMNS] for row, cells in found.items()}
    return {t.short: t for t in map(Text, stems)}
    shutil.copy(os.path.join(target, "debug", "antt"), program)
    stems = sorted(f[: -len(".antt")] for f in os.listdir(TEXTS) if f.endswith(".antt"))
    sys.exit(status)
    target = (
    texts = read_texts()
    try:
    try:
    wanted = set(rows_wanted(texts))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    words = (
    words, green = score(found, rows, control)
    work = os.path.abspath(args.work)
    write_found(os.path.join(work, "out", "found.tsv"), found, control)
    wrong = {name for name, wrong, _, _ in faults.FAULTS if wrong}
"""
"""Plants faults in a copy of antt's compiler of matches and scores which guard sees each. README.md beside this file says what for.
# ---------------------------------------------------------------- planting and building
# ---------------------------------------------------------------- running, and reading a report
# ---------------------------------------------------------------- the command
# ---------------------------------------------------------------- the score
# ---------------------------------------------------------------- what the tool holds: faults, texts, the table
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The guards: a column of the table for each, with the variables that set it.
#!/usr/bin/env python3
--antt PROGRAM skips the copy, the planting and the build, and runs PROGRAM: a program that an earlier run kept.
--self-test builds and runs nothing: it asks whether every edit still fits TREE and whether the table is whole.
]
class CouldNotRun(Exception):
class Text:
COLUMNS = [
def build(tree, work, target, jobs):
def control_bites(found, control):
def fault_names():
def how_it_ended(report, text):
def leaves_the_function_right(on):
def main():
def named(rows):
def one_run(program, work, prelude, text, on, column, variables):
def planted(tree):
def read_table(path):
def read_texts():
def rows_wanted(texts):
def run_all(program, work, texts, jobs):
def score(found, rows, control):
def the_run(args):
def whole(texts, control, rows, wrong):
def write_found(path, found, control):
Everything is written under DIR, and under --target-dir if that is given.
except ImportError:  # run by its path
Exit status: 0 GREEN, 1 RED, 3 COULD NOT RUN. The last line of standard output says which, in one line.
HERE = os.path.dirname(os.path.abspath(__file__))
if __name__ == "__main__":
import argparse
import concurrent.futures
import json
import os
import shutil
import subprocess
import sys
import traceback
NO_FAULT = "-"
PROJECT = '{"name":"scratch","src":"."}\n'
README.md explains the three words, the line and the files under DIR/out.
RIGHT, UNSEEN, BROKE = "right", "unseen", "broke"
SECONDS_A_RUN = 120
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
sys.path.insert(0, HERE)
TABLE = os.path.join(HERE, "expected.tsv")
TEXTS = os.path.join(HERE, "texts")
TREE is an antt tree (the folder that holds Cargo.toml and crates/). It is only read.
try:
usage: run.py --tree TREE --work DIR [--jobs N] [--target-dir DIR] [--antt PROGRAM] [--keep-build]
