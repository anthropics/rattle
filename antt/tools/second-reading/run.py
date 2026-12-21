#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""run.py ANTT OUT [-j N] [--flips SETS] [--twin K/N] [--texts LIST --cache DIR] [PROJECT…]

Reads each text twice with ANTT, a build with tools/cfg/second-reading.toml, and has the kernel hold the two readings together.
README.md beside this file says what the flips and the lines mean. The lines go to OUT/lines.tsv.

  PROJECT      a folder with an antt-project.json: it is checked whole, with no cache, plainly and then under each set of flips
  --flips      sets with ; between, flips with , between; a set may hold flags of antt check, as in --step-limit=100000000
  --twin K/N   each Nth file below the projects' folders, from number K on (the first is 0), is also read with its blanks written out
  --texts LIST single texts, a line each: folder, file, flags, with tabs between. Their imports come from DIR, which is not written.
               A text that is refused or meets a limit before it has a first reading is counted as `not read`

Exit status: 0 nothing moved that a text can read, 1 something did, 2 a control failed or a run gave no report.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
EVERY = "nodes,share,cases,faces,waits,leave;alone"
WHOLE = ["check", "--no-cache", "--allow-holes", "-j", "1", "."]
# With a tactic's list reversed a text says something else, so these lines must come.
UNDER_LISTS = {
    "type": 2,
    "fell": 2,
    "data": 1,
    "record": 1,
    "body open": 1,
    "body unfoldable": 1,
    "body unfolded": 1,
    "body shut": 1,
    "verdict": 1,
}


def run(antt, words, folder, **variables):
    env = {**os.environ, "ANTT_FLIP": "", **{k: str(v) for k, v in variables.items()}}
    quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
    try:
        return f"exit status {subprocess.run([antt, *words], cwd=folder, env=env, timeout=3600, **quiet).returncode}"
    except subprocess.TimeoutExpired:
        return "stopped after an hour"


def taken(report, text, flips, ended):
    said = (
        report.read_text(errors="replace").splitlines()
        if report.exists()
        else [f"no report\t{ended}"]
    )
    report.unlink(missing_ok=True)
    # (a project of which nothing was admitted, or a module stopped, has not been read whole)
    if (
        text.endswith(":.")
        and said[-1].startswith("count")
        and ("admitted=0;" in said[-1] or "modules stopped=0;" not in said[-1])
    ):
        said.append("no report\tnothing was admitted, or a module stopped")
    return [[text, flips, *line.split("\t")] for line in said]


def first_reading(antt, first, folder, words, **variables):
    first.unlink(missing_ok=True)
    return run(antt, words, folder, ANTT_READING_OUT=first, **variables)


def second_reading(antt, report, first, folder, words, flips, **variables):
    flags = [
        part
        for word in flips.split(",")
        if word.startswith("-")
        for part in word.split("=")
    ]
    on = ",".join(word for word in flips.split(",") if not word.startswith("-"))
    report.unlink(missing_ok=True)
    ended = run(
        antt,
        [words[0], *flags, *words[1:]],
        folder,
        ANTT_FLIP=on,
        ANTT_READING_IN=first,
        ANTT_READING_REPORT=report,
        **variables,
    )
    return taken(report, f"{folder}:{words[-1]}", flips, ended)


def single(antt, report, folder, file, flags, sets, cache):
    of = json.loads((folder / "antt-project.json").read_text()).get("name")
    variables = {
        "ANTT_CACHE_DIR": cache,
        "ANTT_READING_SHUTS_THE_CACHE": 1,
        "ANTT_READING_OF": f"{of}." if of else "",
    }
    first, words = (
        report.with_suffix(".first"),
        ["report", "--allow-holes", *flags, file],
    )
    ended = first_reading(antt, first, folder, words, **variables)
    if not first.exists():
        return [
            [
                f"{folder}:{file}",
                "",
                "not read"
                if ended in ("exit status 1", "exit status 3")
                else "no report",
                ended,
            ]
        ]
    lines = [
        line
        for flips in sets
        for line in second_reading(
            antt, report, first, folder, words, flips, **variables
        )
    ]
    first.unlink()
    return lines


def twin(antt, scratch, folder, file, cache):
    scratch.unlink(missing_ok=True)
    ended = run(
        antt,
        ["info", file],
        folder,
        ANTT_READING_TWIN=scratch,
        ANTT_CACHE_DIR=cache,
        ANTT_READING_SHUTS_THE_CACHE=1,
    )
    # (status 2: the file is no module of the project)
    if ended == "exit status 2":
        return [[f"{folder}:{file}", "twin", "not read", ended]]
    return taken(scratch, f"{folder}:{file}", "twin", ended)


def project_of(file):
    return next(
        folder for folder in file.parents if (folder / "antt-project.json").exists()
    )


def kind(line):
    return f"{line[2]} {line[5]}" if line[2] in ("body", "undecided") else line[2]


def tally(lines):
    """The kinds of line, but for those that follow from another; and the sums of the counts."""
    kinds, counts = collections.Counter(), collections.Counter()
    for line in lines:
        if line[2] == "count":
            counts.update(
                {k: int(n) for k, n in (part.split("=") for part in line[3].split(";"))}
            )
        elif line[4:5] != ["below"]:
            kinds[kind(line)] += 1
    return kinds, counts

