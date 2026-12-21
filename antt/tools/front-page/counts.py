#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Counts what docs/overview.md quotes of this folder, and writes the figures between its marks.

  counts.py           prints the figures
  counts.py --write   renews them there, with today's date

A code line holds a character once comments are removed; tests and test-only items do not count.
"""

import datetime
import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOKEN = re.compile(
    r"""//[^\n]*|/\*|(?<![A-Za-z0-9_])[bc]?r(#*)"|"(?:\\.|[^"\\])*"|'\\.[^']*'|'[^'\n]'""",
    re.S,
)
TEST = re.compile(
    r"#\[cfg\((test|antt_second_reading)\)\]|#\[cfg\(any\(test,\s*antt_\w+\)\)\]|#\[cfg\(all\(test[^\]]*\)\]"
)
ITEM = re.compile(
    r'(pub(\s*\([^)]*\))?\s+)?((unsafe|const|async|extern(\s*"S*")?|default)\s+)*'
    r"(fn|mod|impl|struct|enum|trait|use|const|static|type|macro_rules|union|extern)\b"
)
# A crate is in no figure if a file of this name lies in its folder or in the one above.
NOT_COUNTED = "NOT-COUNTED"
ELABORATOR = ("elab", "matches", "tree", "values", "refiner", "tactics")
MOD = re.compile(r"(pub(\s*\([^)]*\))?\s+)?mod\s+(\w+)\s*;")


def fill(text: str, by: str) -> str:
    return re.sub(r"[^\n]", by, text)


def mask(src: str) -> str:
    """Blanks comments, and writes S over what strings and characters hold."""
    out, at = [], 0
    while found := TOKEN.search(src, at):
        start, end = found.span()
        out.append(src[at:start])
        if found[0] == "/*":
            depth = 1
            while depth and (mark := re.compile(r"/\*|\*/").search(src, end)):
                depth += 1 if mark[0] == "/*" else -1
                end = mark.end()
            out.append(fill(src[start:end], " "))
        elif found[0].startswith("//"):
            out.append(fill(found[0], " "))
        elif found[0].startswith("'"):
            out.append(fill(found[0], "S"))
        else:
            if found[1] is not None:
                close = '"' + found[1]
                end = src.index(close, end) + len(close)
            out.append('"' + fill(src[start + 1 : end - 1], "S") + '"')
        at = end
    return "".join(out) + src[at:]


def item_end(text: str, at: int, is_item: bool) -> int:
    depth = 0
    for j in range(at, len(text)):
        c = text[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            if depth == 0:
                return j
            depth -= 1
            if depth == 0 and c == "}":
                rest = re.compile(r"[ \t]*([,;\n])").match(text, j + 1)
                if is_item or (rest and rest[1] == "\n"):
                    return j + 1
                if rest:
                    return rest.end()
        elif depth == 0 and (c == ";" or (c == "," and not is_item)):
            return j + 1
    return len(text)


def without_tests(text: str) -> tuple[str, list[str]]:
    """The text with test-only items blanked, and the modules that such items declare."""
    out, modules, at = [], [], 0
    while found := TEST.search(text, at):
        head = found.end()
        while True:
            head += len(text[head:]) - len(text[head:].lstrip())
            if not text.startswith("#[", head):
                break
            depth = 0
            for head in range(head + 1, len(text)):  # noqa: B020
                depth += (text[head] == "[") - (text[head] == "]")
                if depth == 0:
                    break
            head += 1
        end = item_end(text, head, bool(ITEM.match(text, head)))
        if declared := MOD.match(text, head):
            modules.append(declared[3])
        out += [text[at : found.start()], fill(text[found.start() : end], " ")]
        at = end
    return "".join(out) + text[at:], modules


def crates() -> dict[str, pathlib.Path]:
    """The folder of each crate that is counted, by the crate's name."""
    folders = ("crates/*", "kernels/*", "kernels/*/*")
