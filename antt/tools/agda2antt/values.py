#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Check that a converted library COMPUTES what Agda computes.

    tools/agda2antt/values.py --agda2antt BIN --antt BIN --library L.agda-lib --work WORK --project DIR
                              [--at-least N] [--seconds N]

WORK is the work directory of the 'agda2antt port' (or 'dump' and 'emit') run that wrote DIR.
DIR holds antt-project.json and src/.

'agda2antt sample --first-order' applies every first-order function in WORK's dumps to small
arguments and asks Agda for the values. This script asks antt for the values of the translated
terms, over a temporary copy of DIR, and compares the two as trees of constructors.
It exits 0 only if every term has the same value on both sides and there are --at-least N of them.

DIR must be what the converter under test wrote: nothing here ties the two together.
A clean run says little beyond the functions sampled (README.md, "The name table and the value
sampler").
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

PER_MODULE = 40  # terms in one generated antt module
ZERO, SUC = "Agda.Builtin.Nat.zero", "Agda.Builtin.Nat.suc"


def alias_of(module):
    """The name under which the sampler's terms bring a module in (src/emit/mod.rs alias_of)."""
    return module.replace(".", "⋅") if "." in module else module + "⋅"


def constructors(names_tsv, libraries):
    """Every spelling of a constructor to 'Module.c': Agda's 'Module.Type.c' and 'Module.c'; antt's through the module's
    alias, and whole, with the name of its library (one of 'libraries') in front, which is how 'antt nf' prints it."""
    known = {}
    with open(names_tsv, encoding="utf-8") as table:
        for row in table:
            agda_name, module, identifier, kind = row.rstrip("\n").split("\t")[:4]
            if kind == "constructor":
                whole = [f"{library}.{module}.{identifier}" for library in libraries]
                for spelling in (
                    agda_name,
                    f"{module}.{identifier}",
                    f"{alias_of(module)}.{identifier}",
                    *whole,
                ):
                    known[spelling] = f"{module}.{identifier}"
    return known


def parse(text):
    """'f (g 1) x' as nested tuples; a numeral as an int. No recursion: antt prints long suc chains."""

    def close(items):
        if not items:
            raise ValueError("an empty application")
        if len(items) == 1:
            return items[0]
        if isinstance(items[0], int):
            raise ValueError("a numeral is applied")
        return items[0] + tuple(items[1:])

    open_applications = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            open_applications.append([])
        elif token == ")":
            if len(open_applications) == 1:
                raise ValueError("a parenthesis is not opened")
            inner = close(open_applications.pop())
            open_applications[-1].append(inner)
        else:
            open_applications[-1].append(int(token) if token.isdecimal() else (token,))
    if len(open_applications) != 1:
        raise ValueError("a parenthesis is not closed")
    return close(open_applications[0])


def canonical(tree, known):
    """The tree with each constructor under one name and each chain of suc as a number."""
    sucs = 0
    while not isinstance(tree, int) and known.get(tree[0]) == SUC and len(tree) == 2:
        sucs += 1
        tree = tree[1]
    if isinstance(tree, int):
        return sucs + tree
    if tree[0] not in known:
        raise ValueError(f"{tree[0]} is not a constructor of the converted library")
    if known[tree[0]] == ZERO and len(tree) == 1:
        return sucs
    if sucs:
        raise ValueError("suc of something that is not a number")
    return (known[tree[0]],) + tuple(
        canonical(argument, known) for argument in tree[1:]
    )


def value(record, known):
    """(tree, None), or (None, why there is no value)."""
    if record is None:
        return None, "no answer"
    if record.get("status") != "ok":
        return None, f"{record.get('status')}: {str(record.get('error'))[:200]}"
    try:
        return canonical(parse(record["value"]), known), None
    except (ValueError, RecursionError) as why:
        return None, f"{why}: {record['value'][:160]}"


def libraries_of(project):
    """(the names that begin a path in the texts of the project in the folder 'project': its own and those of its mounts; its own name)."""
    path = os.path.join(project, "antt-project.json")
    with open(path, encoding="utf-8") as file:
        said = json.load(file)
    if os.path.normpath(said.get("src", "src")) != "src":
        sys.exit(
            f'values: {path} names another source root than "src", which is where the converted modules are looked for'
        )
    return [said["name"], *said.get("mounts", {})], said["name"]


def antt_values(antt, project, library, terms, seconds):
    """antt's normal form of each term, in the shape of the sampler's VALUES.json. 'library' is the name of the library in project/src."""
    environment = dict(os.environ, ANTT_CACHE_DIR=os.path.join(project, ".cache"))

    def run(*arguments):
        try:
            done = subprocess.run(
                [antt, *arguments],
                cwd=project,
                env=environment,
                capture_output=True,
                text=True,
                timeout=seconds,
            )
        except subprocess.TimeoutExpired:
            return None, "", f"no answer within {seconds} s"
        return done.returncode, done.stdout, done.stderr
