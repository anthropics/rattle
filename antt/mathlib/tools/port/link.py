#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Joins the translator's names to the library's, by the tables in TOP/names.

  link.py names TOP        prints the translator's name for each Lean name, and the labels of records
  link.py has TOP          prints the translator's names of what the library declares outside Base
  link.py flat TOP SRC     rewrites the copy of Base in SRC into the translator's spelling, with no named blocks
  link.py drafts TOP OUT   points the drafts in OUT/draft at the library
  link.py held TOP OUT     counts what OUT/held.tsv says was compared with Lean, and lists the rest in unheld.txt

The translator calls its own library ml. After this, what the drafts declare is in proof, and the rest in mathlib.
"""

import json
import os
import re
import sys
from collections import Counter
from functools import cache
from multiprocessing import get_context
from pathlib import Path
from textwrap import dedent, indent

PATH = re.compile(r"(?<![^\s({⦃;,])ml((?:\.[^\s.(){}⦃⦄;,]+){2,})")
# Before N, the library writes the prefix sc of a binder as smc.
PREFIX = re.compile(r"(?<![\w'-])sc(?=N(?![^\W\d₀-₉]|-))")
BY_HAND = re.compile(r"(Base|SolverAdapter|Link)\b")
WORD = re.compile(r"[A-Z]?[a-z]{3,}|[A-Z]{4,}(?![a-z])")
NAME = re.compile(PATH.pattern + r"|[^\s.(){}⦃⦄;,]+")
UNFOLD = re.compile(
    r"(?<![^\s(])(unfolding(?: \S+|\n {4,}\S+)+|unfold(?:\s+\S+)+?(?=\s+in\s))"
)
NO_LINE = re.compile(r"(\w+ )*?(abbrev|mutual)\s")
TOKEN = re.compile(r"--.*|[^\s(){}⦃⦄;,]+")
LINE = re.compile(r" *(--|(unfoldable |pub )*(mod|from|use|infix.?) )")
BLOCK = re.compile(r" *(?:pub )?mod (\S+)(?:|\s.*)\swhere\n", re.S)
IMPORT = re.compile(r"((?:unfoldable |pub )*)from (\S+) use(.*)", re.S)
MODULE = re.compile(r"use mathlib\.(\S+?)([^\s.]+)(?: as (\S+))?\s*")
HEAD = re.compile(
    r" *(?:(?:instance|pattern|unfoldable|abbrev|axiom|pub|data|record|ruleset) )*(\S+)"
)
ESCAPE = re.compile("[«»]")
LABEL = re.compile(r"(?:[{⦃;] *|\n +)(?=\S+ =\s)")
# What a declaration binds: binders with a type, λ, let, branches, fields and helpers, the left side of a clause.
BINDS = re.compile(
    r"[({⦃]([^(){}⦃⦄:=]+)\s:\s|λ\s([^λ]*?)\.\s|\blet (.*?) [=:]\s|[\[|] (.*?) ↦|^ +(.*?) :\s"
    r"|^ *(?!pub |ruleset |unfold)\S+ ((?:[^:={⦃\n]|[{⦃].*?[}⦄])*?) =\s",
    re.M,
)
own, index, hand, spelling, unfolds = {}, {}, {}, {}, {}


def table(top, name):
    text = Path(top, f"names/{name}.tsv").read_text("utf-8")
    return [row.split("\t") for row in text.splitlines()]


def rows(top, base=False):
    """Lean's name or nothing, the translator's name, the module, and the name there.
    In the tables, a line "# MODULE" stands before the rows of each module.
    The translator has its own table for Base, so Lean's names for Base are left out unless asked for."""
    for path in sorted(Path(top, "names").glob("[A-Z]*.tsv")):
        module = ""
        for row in path.read_text("utf-8").splitlines()[1:]:
            if row.startswith("# "):
                module = row[2:]
                continue
            lean, written, there, key = (row + "\t" * 3).split("\t")[:4]
            last = written.rsplit(".", 1)[-1]
            lean *= base or path.stem != "Base"
            yield lean, key or written.replace(".", "-"), module, there or last


def usable(row):
    """The library declares the name. A field (.label) has no function of the form that the translator calls."""
    return row[2] and not row[3].startswith(".")


@cache
def file_of(top, module):
    """The module without the names of blocks at its end."""
    whole = module
    # The files of Base.Prop and Base.Sets are in coded/src.
    while not any(
        Path(top, src, name.replace(".", "/") + ".antt").exists()
        for src, name in (("src", module), ("coded/src", module.partition("Base.")[2]))
    ):
        if "." not in module:
            sys.exit(
                f"link.py: names/ lists the module {whole}, but neither src nor coded/src has a file for it"
            )
        module = module[: module.rindex(".")]
    return module


@cache
def by_hand(top):
    """The file, the translator's name, the module and the name there, for what is written by hand."""
    made = (r for r in rows(top) if usable(r) and BY_HAND.match(r[2]))
    return [(file_of(top, r[2]), *r[1:]) for r in made]


def parts(text):
    """The imports, heads of blocks and declarations of a file, each with the blocks around it."""
    around, found, at, alone = [], [], -1, True
    for line in text.lstrip("\n").splitlines(keepends=True):
        depth = len(line) - len(line.lstrip(" "))
        if line != "\n" and (
            at < 0 or depth < at or depth == at and (alone or LINE.match(line))
        ):
            around, at = [b for b in around if b[0] < depth], depth
            found.append([around, ""])
        found[-1][1] += line
        alone = line == "\n" or LINE.match(found[-1][1])
        if at >= 0 and (block := BLOCK.fullmatch(found[-1][1])):
            around, at = [*around, (at, block[1], block[0])], -1
    return found


def flat(top, path, module):
    """The text of one module of Base in the translator's spelling, with no named blocks."""
    key = {(m, ESCAPE.sub("", x)): (file, name) for file, name, m, x in by_hand(top)}
    found = [
        (
            [b[1] for b in around if b[1] not in ("_", "Root")],
            "".join(b[2] for b in around),
            text,
        )
        for around, text in parts(re.sub(r" +-- .*", "", path.read_text("utf-8")))
    ]
    # Maps each way to write a name (whole path, path in this file, path after an imported module) to the translator's name.
    has = {f"mathlib.{m}.{x}": name for (m, x), (_, name) in key.items()}
    used = filter(None, (MODULE.fullmatch(text) for *_, text in found))
    for head, far in [("", module), *((m[3] or m[2], m[1] + m[2]) for m in used)]:
        for (m, x), (file, name) in key.items():
            if file == file_of(top, far) and (m + ".").startswith(far + "."):
                kept = f"{head}.{name}" if far == file else name
                has[f"{head}{m[len(far) :]}.{x}".lstrip(".")] = kept.lstrip(".")
    out = {}
    for n, (named, _, text) in enumerate(found):
        # A name in a block that no table lists is joined to the block's name by a dash.
        if named and not LINE.match(text):
            path = [*named, ESCAPE.sub("", HEAD.match(text)[1])]
            has.setdefault(".".join(path), "-".join(path))
        if m := IMPORT.fullmatch(text.strip()):
            inner = ".".join([module, *named, m[2]])
            near = any((x + ".").startswith(inner + ".") for x, _ in key)
            far = inner if near else m[2].removeprefix("mathlib.")
            out[n] = ""
            leaves = ESCAPE.sub("", m[3]).split(",")
            for there, *_, here in (x.split() * 2 for x in leaves if x.strip()):
                ours = (far, there) in key
                file, name = key[far, there] if ours else (m[2], there)
                kept = name if ours and (file != far or here == there) else here
                if ours or not named:
                    has.setdefault(".".join([*named, here]), kept)
                # A line that imports from a block of this file is left out, as the block is, and so is an unlisted name in a named block.
                if not near and (kept := has.get(".".join([*named, here]))):
                    leaf = name + f" as {kept}" * (kept != name)
                    out[n] += f"{m[1]}from {'mathlib.' * ours}{file} use {leaf}\n"
    for n, (named, around, text) in enumerate(found):
        code = dedent(text)
        binds = (m[m.lastindex] for m in BINDS.finditer(around + code))
