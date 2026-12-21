#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Compares the debug-only checks in antt's crates with docs/debug-only-checks.md.

A debug-only place is a line of code that mentions debug_assert!, debug_assert_eq!, debug_assert_ne!
or debug_assertions. Places are counted by file and enclosing item, not by line, so that an edit
elsewhere in the file changes nothing. It reads src and build.rs of each crate under crates/ and kernels/, but
for folders that hold a file NOT-LISTED, and except the files of a module declared under #[cfg(test)]. A test inside another file is read like any other code:
to skip it the program would have to find where it ends, and a slip there would hide real code.

  places.py --check   compare with the table; exit 1 and say what to do if they differ
  places.py --list    print what is found: file, item, number of places (tab-separated)
  places.py --cases   run the program's own cases (below); exit 1 if one fails
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
TABLE = ROOT / "docs" / "debug-only-checks.md"
LETTERS = "KPRNSDOLT"
PLACE = re.compile(r"\bdebug_assert(?:_eq|_ne)?\s*!|\bdebug_assertions\b")
HEADER = re.compile(
    r"^[ \t]*(?:pub(?:\([^)]*\))?[ \t]+)?(?:(?:unsafe|const|async|default|extern)[ \t]+)*"
    r"(fn\b|mod\b|struct\b|enum\b|union\b|trait\b|impl\b|macro_rules!)\s*((?:<[^{;]*?>\s*)?[^{;(]*)",
    re.M,
)
RAW_STRING = re.compile(r'[bc]?r(#*)"')
CHAR = re.compile(r"'(?:\\.[^']*|[^\\'])'")
TEST_MODULE = re.compile(
    r"#\[cfg\(test\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*;"
)


class Unreadable(Exception):
    pass


def blanked(src):
    """src with comments, strings and char literals, delimiters included, turned to spaces (newlines
    kept). Raises Unreadable if the brackets of what is left do not pair up: then some code may have
    been taken for a string or a comment, and a place in it would be missed."""
    out, i, n = list(src), 0, len(src)
    while i < n:
        c, two = src[i], src[i : i + 2]
        if two == "//":
            j = src.find("\n", i)
            j = n if j < 0 else j
        elif two == "/*":
            depth, j = 1, i + 2
            while j < n and depth:
                if src[j : j + 2] == "/*":
                    depth, j = depth + 1, j + 2
                elif src[j : j + 2] == "*/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
        elif m := RAW_STRING.match(src, i):
            j = src.find('"' + m.group(1), m.end())
            j = n if j < 0 else j + 1 + len(m.group(1))
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j += 1
        elif c == "'" and (m := CHAR.match(src, i)):
            j = m.end()
        else:
            i += 1
            continue
        for k in range(i, min(j, n)):
            if out[k] != "\n":
                out[k] = " "
        i = j
    code, open_ = "".join(out), []
    for c in code:
        if c in "([{":
            open_.append(c)
        elif c in ")]}":
            if not open_ or open_.pop() + c not in ("()", "[]", "{}"):
                raise Unreadable
    if open_:
        raise Unreadable
    return code


def test_modules(path, code):
    """The files and folders of the modules that the file at path declares under #[cfg(test)]."""
    home = (
        path.parent if path.stem in ("lib", "main", "mod") else path.parent / path.stem
    )
    for m in TEST_MODULE.finditer(code):
        yield home / (m.group(1) + ".rs")
        yield home / m.group(1)


def name_of(kind, rest):
    rest = " ".join(rest.split())
    for _ in range(4):
        rest = re.sub(r"<[^<>]*>", "", rest)
    rest = rest.split(" where ")[0].strip()
    if kind == "impl":
        return rest.split(" for ")[-1].split("::")[-1].strip()
    return re.match(r"\w*", rest).group(0)


def groups_in(code):
    """{item: number of places} for one file's blanked code. The item is the innermost fn around the
    place, with the type or trait whose block it stands in; outside any fn, the innermost named item."""
    found, stack, pending, round_, line, seen = {}, [], None, 0, 1, set()
    headers = {m.start(1): m for m in HEADER.finditer(code)}
    places = {m.start() for m in PLACE.finditer(code)}
    for i, c in enumerate(code):
        if i in headers:
            m = headers[i]
            pending = (m.group(1), name_of(m.group(1), m.group(2)))
        if i in places and line not in seen:
            seen.add(line)
            fns = [k for k, (kind, _) in enumerate(stack) if kind == "fn"]
            named = [s for s in stack if s[1]]
            if fns:
                owner = next(
                    (
                        s[1]
                        for s in reversed(stack[: fns[-1]])
                        if s[0] in ("impl", "trait")
                    ),
                    None,
                )
                item = (owner + "::" if owner else "") + stack[fns[-1]][1]
            else:
                item = named[-1][1] if named else "(file)"
            found[item] = found.get(item, 0) + 1
        if c == "{":
            stack.append(pending or ("", ""))
            pending = None
        elif c == "}":
            stack.pop()
            pending = None
        elif c in "([":
            round_ += 1
        elif c in ")]":
            round_ -= 1
        elif c == ";" and round_ == 0:
            pending = None
        elif c == "\n":
            line += 1
    return found


def found():
    """({(file, item): places}, [what is wrong]) for the tree, but for folders that hold a file NOT-LISTED."""
    files = [
        p
        for part in ("src/**/*.rs", "build.rs")
        for at in ("crates/*", "kernels/*", "kernels/*/*")
        for p in sorted(ROOT.glob(f"{at}/{part}"))
        if not any((it / "NOT-LISTED").exists() for it in p.parents)
    ]
    codes, bad = {}, []
    for p in files:
        try:
            codes[p] = blanked(p.read_text())
        except Unreadable:
            bad.append(
                f"{p.relative_to(ROOT)}: places.py cannot read this file: once comments and strings are taken out, "
                "its brackets do not pair up. If the file compiles, the tool is wrong: fix blanked() in "
                "tools/debug-only-places/places.py and add this shape to CASES"
            )
    tests = {t for p, code in codes.items() for t in test_modules(p, code)}
    out = {}
    for p, code in codes.items():
        if p in tests or tests & set(p.parents):
            continue
        for item, n in groups_in(code).items():
            out[(p.relative_to(ROOT).as_posix(), item)] = n
    return out, bad


def listed(text):
    """({(file, item): places}, [what is wrong]) for the table's text."""
