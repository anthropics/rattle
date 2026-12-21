#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""reach.py OUT FOLDER...: deletes OUT/src and writes there the modules of this library that the .antt and .rt files in those folders import, directly or not.

OUT/antt-project.json has to be a link to this library's."""

import re
import shutil
import sys
from functools import cache
from pathlib import Path

SRC = Path(__file__).resolve().parent.parent / "src"
CHILD = re.compile(r"^pub mod (\S+)\n", re.M)
COMMENT = re.compile(r"--(?<!\S--) .*")
PATH = re.compile(r"mathlib\.(?<![\w.'-]mathlib\.)([^\s(){}\[\]⦃⦄,;]+)")
WORD = re.compile(r"[^\s(){}\[\]⦃⦄,;]+")


@cache
def file_of(path):
    """The file of the longest beginning of the dotted path that is a module, or None."""
    head = path.rpartition(".")[0]
    file = SRC / (path.replace(".", "/") + ".antt")
    return file if file.is_file() else file_of(head) if head else None


@cache
def is_folder(path):
    return (SRC / path.replace(".", "/")).is_dir()


def named(file):
    """The library's files that this one names, by a whole path or by a path from a folder."""
    text = CHILD.sub("", COMMENT.sub("", file.read_text("utf-8", "replace")))
    paths = set(PATH.findall(text.replace("package.mathlib.", "mathlib.")))
    own = (
        ".".join(file.relative_to(SRC).with_suffix("").parts)
        if SRC in file.parents
        else ""
    )
    folders = {it for it in paths | {own} if it and is_folder(it)}
    # In Order.antt, and after `from mathlib.Order use`, `Basic` means Order/Basic.antt.
    opened = folders & {own, *re.findall(r"from\s+mathlib\.(\S+)", text)}
    short = {(it.rpartition(".")[2], it) for it in folders}
    short |= {
        (b, a)
        for a, b in re.findall(r"mathlib\.(\S+)\s+as\s+(\S+)", text)
        if a in folders
    }
    heads = () if own else re.findall(r"from\s+(\S+)\s+use", text)
    opened |= {a for b, a in short if b in heads}
    for word in set(WORD.findall(text)) if folders else ():
        head, _, rest = word.partition(".")
        paths |= {
