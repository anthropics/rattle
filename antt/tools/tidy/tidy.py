#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Tidies antt files without changing what antt's kernel checks.

Drops needless brackets, writes much-used constructors without their type, gives each module one
list of names and runs `antt fmt`. A file whose kernel terms would change is left as it was, and so
is one with a block comment. Only the named files are checked again, so name a module's children with it.
TODO: remove this tool when antt tidies by itself.

Usage: tidy.py --self-test
       tidy.py [--root DIR] [--order NAMES] [--last NAME] [--values MODULE] FILE.antt...
  --root    the folder that holds the projects being tidied (default: the current one)
  --order   libraries, then folders, in the order their imports should come
  --last    a folder whose imports come after the others
  --values  a module whose definitions of its own type are treated as constructors
ANTT names the program. The status is 1 if a file was left as it was.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
try:
    from ..antt_lines import turned
except ImportError:  # run by its path
    from antt_lines import turned

options = argparse.ArgumentParser(usage=__doc__)
options.add_argument("--root", type=Path, default=Path())
options.add_argument("--order", default="")
options.add_argument("--last")
options.add_argument("--values", default="")
options.add_argument("--self-test", action="store_true")
options.add_argument("files", nargs="*", type=Path)
OPTIONS = options.parse_args()
PROJECTS = (
    {
        f.parent: json.loads(f.read_text())
        for f in OPTIONS.root.resolve().rglob("antt-project.json")
    }
    if OPTIONS.files
    else {}
)
LIBRARIES = {
    p["name"]: folder / p.get("src", "src")
    for folder, p in PROJECTS.items()
    if "name" in p
}
ORDER = OPTIONS.order.split()
VALUES, VALUE = OPTIONS.values, OPTIONS.values.rpartition(".")[2]
ANTT_DECL = re.compile(
    r"(\s*)((?:instance |unfoldable |abbrev )*)pub (?:(data|record) )?(\S+)"
)
USE = re.compile(
    r"^(?:use|from) (\S+?)"
    r"(?:\.\{([^{}]*)\}| use(?!\S)((?:(?! --).|\n(?= ))*)|( as \S+))?\n(?! )",
    re.M,
)
# a line that brings nothing once its unused names are cut out
EMPTIED = re.compile(
    r"^( *)(?:use (.*\{\s*\})?|from\s(?:(?!--| [:=] ).|\n(?=\1 ))*? use *(?:\n +)*)\n(?!\1 +\S)",
    re.M,
)
NAME = r"[^\s(){}⦃⦄.;,«»]"
# Bare, these would be read as the library's.
LIBRARY = set(
    "none some zero suc true false inl inr yes no refl tt id min max pure".split()
)
MANY = 3


@dataclass
class Decl:
    kind: str
    name: str
    members: list = field(default_factory=list)
    text: str = ""


def antt_decls(file):
    decls, inside = [], None
    for line in re.sub(r"--.*", "", file.read_text()).splitlines():
        indent = len(line) - len(line.lstrip())
        if inside is not None and line.strip() and indent <= inside:
            inside = None
        if decls and not ANTT_DECL.match(line) or inside is not None:
            decls[-1].text += line + "\n"
        if inside is not None:
            f = re.match(r"(?:pub )?([^:(){}→]+?) :(\s|$)", line.strip())
            if f and indent == inside + 2:
                decls[-1].members += f[1].replace("«", "").replace("»", "").split()
            continue
        m = ANTT_DECL.match(line)
        if (
            m
            and m[4] not in ("use", "mod", "pure")
            and not re.match(r"from\s+[^\s:{]", line[m.start(4) :])
            and "instance" not in m[2]
            and "◌" not in m[4]
        ):
            decls.append(Decl(m[3] or "def", m[4].strip("«»"), text=line + "\n"))
            inside = indent if m[3] else None
    return decls


def source(module):
    name, _, rest = module.partition(".")
    library = LIBRARIES.get(name)
    file = library and library / (rest.replace(".", "/") + ".antt")
    return file if file and file.exists() else None


def blank(text):
    """The text with its comments replaced by spaces."""
    return re.sub(r"--.*", lambda m: " " * len(m[0]), text)


def has_a_block_comment(text):
    return "{-" in re.findall(r'"(?:\\.|[^"\\\n])*"|--.*|\{-', text)


def closing(code, at):
    depth = 0
    for i in range(at, len(code)):
        depth += (code[i] == "(") - (code[i] == ")")
        if not depth:
            return i
    return None


def indent(code, at):
    return len(re.match(" *", code[code.rfind("\n", 0, at) + 1 :])[0])


def ends(code, start, end):
    """Whether nothing of the same term follows the bracket from start to end."""
    inner = code[start + 1 : end]
    while inner != (inner := re.sub(r"\([^()]*\)", "", inner)):
        pass
    after = re.match(r"\s*(\S*)", code[end + 1 :])
    depth = indent(code, start)
    outer = re.findall(rf"^ {{0,{depth - 1}}}\S.*", code[:start], re.M) if depth else []
    in_block = not outer or re.search(r"\b(do|where) *$", outer[-1])
    below = indent(code, end + 1 + after.start(1)) < depth + bool(in_block)
    starts = re.fullmatch(r"(?!then$|else$|in$)\w.*|[|\]]|", after[1])
    return "," not in inner and (
        after[0].startswith(")") or "\n" in after[0] and below and starts
    )


def outside_comments(pattern, new, text):
    """Replaces each match in the code that spans no comment, unless `new` gives None."""
    code = blank(text)
    for m in reversed(list(re.finditer(pattern, code))):
        to = new(m, code)
        if to is not None and text[m.start() : m.end()] == m[0]:
            text = text[: m.start()] + to + text[m.end() :]
    return text


def brackets(text):
    text = outside_comments(r"(?<= )\(hlevel\)", lambda m, _: "hlevel", text)
    text = outside_comments(r"(?<=[})])\s+→ (?=[({][^():{}]+ : )", telescope, text)
    sorts = r"\{([^{}:]+) : Type 0\}\s+\{(?=[^{}:]+ : Type 0\})"
    while text != (text := outside_comments(sorts, lambda m, _: f"{{{m[1]} ", text)):
        pass
    code, drop = blank(text), set()
    for m in re.finditer(r"(?<=\s)\((?=do\b|λ )", code):
        end = closing(code, m.start())
        drop |= {m.start(), end} if end and ends(code, m.start(), end) else set()
    return "".join(c for i, c in enumerate(text) if i not in drop)


def telescope(m, code):
    """Drops the arrow between two named arguments."""
    depth, i = 0, m.start()
    while i and (i == m.start() or depth):
        i -= 1
        depth += (code[i] in ")}") - (code[i] in "({")
    named = re.match(r"[({][^():{}]+ : ", code[i:])
    end = closing(code.replace("{", "(").replace("}", ")"), m.end())
    binder = end and re.match(r"\s+[→({]", code[end + 1 :])
    paired = re.search(r"×\s*$", code[:i])
    return " " if named and binder and not paired else None


def word(name):
    return rf"(?<!{NAME})(?<!\.){re.escape(name)}(?!{NAME})"


def constructors(uses):
    """For each type brought in, the path that its constructors are brought from, and their names."""
    out = {}
    for module, items in uses.items():
        for d in antt_decls(source(module)) if source(module) else []:
            if d.kind == "data" and d.name in items:
                out[d.name] = (f"{module}.{d.name}", d.members)
    if (VALUES, "") in uses[""]:
        names = [d.name for d in antt_decls(source(VALUES)) if f": {VALUE}\n" in d.text]
        out[VALUE] = (VALUES, names)
    return out


def unqualify(body, uses, overload):
    """Rewrites `T.c` to `c`, and adds `c` to the names brought in."""
    owners = constructors(uses)
    code = re.sub(
        rf"(?<=[{{;])\s*(?:{NAME}|[.«»])+ =|^ +pub {NAME}+ :",
        "",
        blank(body),
        flags=re.M,
    )
    found = re.findall(rf"(?<!{NAME})(?<!\.)({NAME}+)\.({NAME}+)", code)
    found = [(t, c) for t, c in found if c in owners.get(t, ("", ""))[1]]
    bare = {
        c for path, items in uses.items() if path and not source(path) for c in items
    }
    chosen = set()
    for t, (home, members) in owners.items():
        known = set(uses.get(home, [])) & set(members)
        used = {c for owner, c in found if owner == t}
        taken = {c for c in used - known if re.search(word(c), code)}
