































































                    done = False
                    print(f"{file} is left as it was: tidying would change", *names)
                decls[-1].members += f[1].replace("«", "").replace("»", "").split()
                file.write_text(text)
                for names in tidy([file], old, False).values():
                out[d.name] = (f"{module}.{d.name}", d.members)
            (a, b, tidied(a, True, below * ("mod" in a)))
            and "instance" not in m[2]
            and "◌" not in m[4]
            and m[4] not in ("use", "mod", "pure")
            and not re.match(r"from\s+[^\s:{]", line[m.start(4) :])
            antt("check", folder)  # fills the cache
            antt("fmt", file)
            antt("fmt", file)
            chosen |= {(t, c) for c in free}
            continue
            continue
            decls.append(Decl(m[3] or "def", m[4].strip("«»"), text=line + "\n"))
            decls[-1].text += line + "\n"
            del old[file]
            del old[file]
            f = re.match(r"(?:pub )?([^:(){}→]+?) :(\s|$)", line.strip())
            file.write_text(before[file])
            file.write_text(tidied(file.read_text(), overload, takers(file)))
            file: [n for n in old[file] if old[file][n] != new.get(n)]
            for a in (old, turned(old))
            for file, new in kernels(files).items()
            for file, text in before.items():
            for i in items
            for old, b in EXAMPLES
            i
            if d.kind == "data" and d.name in items:
            if f and indent == inside + 2:
            if needed(path, i, blank(body))
            if new != old[file]
            if tidy([file], old, True):
            inside = indent if m[3] else None
            inside = None
            items, key=lambda c, order=members: order.index(c) if c in order else -1
            m
            names if items else [(path, alias)]
            or any(i in re.findall(NAME + "+", code) for code in below)
            path, items, alias = path + ".*", "", listed.strip()[1:]
            print("All files are left as they were: together they would change")
            print(f"{file} is left as it was: antt does not accept it")
            print(f"{file} is left as it was: write its {{- -}} comments with --")
            prune(file, report)
            return i
            text = text[: m.start()] + to + text[m.end() :]
        "",
        "use L.A.{Color}\nuse L.A.Color.{red, green}\nx : Color\nx = f green red red\n",
        "use L.A.{Color}\nuse L.A.Color.{red}\nx : Color\nx = record r { red.a = red; b = red; c = red }\n",
        "use L.A.{Color}\nx : Color\nx = f Color.green Color.red Color.red\n",
        "use L.A.{Color}\nx : Color\nx = record r { red.a = Color.red; b = Color.red; c = Color.red }\n",
        (ours, parts[0] not in ORDER, OPTIONS.last in parts, folder, parts)
        (path, written(path[:-2], ["*" + alias]))
        )
        )
        ):
        [program, command, file.name], capture_output=True, text=True, cwd=file.parent
        ]
        ]
        after[0].startswith(")") or "\n" in after[0] and below and starts
        agree = kernels(list(old)) == old
        below = takers(Path(folder, "P.antt"))
        blank(body),
        body = re.sub(rf"(--.*)|{word(f'{t}.{c}')}", lambda m, c=c: m[1] or c, body)
        c for path, items in uses.items() if path and not source(path) for c in items
        changed = {
        depth += (code[i] == "(") - (code[i] == ")")
        depth += (code[i] in ")}") - (code[i] in "({")
        drop |= {m.start(), end} if end and ends(code, m.start(), end) else set()
        elif has_a_block_comment(file.read_text()):
        else (ours,)
        else (path, f"use {path}{alias}\n")
        end = closing(code, m.start())
        f.parent: json.loads(f.read_text())
        file: {d["name"]: d["kernel"] for d in report["declarations"]}
        flags=re.M,
        for d in antt_decls(source(module)) if source(module) else []:
        for f in OPTIONS.root.resolve().rglob("antt-project.json")
        for file in changed:
        for file in files:
        for file in tidy(list(old), old, True):  # a file it uses may be the cause
        for file, report in zip(files, reports(files), strict=True)
        for file, report in zip(files, reports(files), strict=True):
        for path, alias in uses.pop("")
        free = used - LIBRARY - (taken - bare if overload and t != VALUE else taken)
        home, members = owners[t]
        i -= 1
        if (
        if decls and not ANTT_DECL.match(line) or inside is not None:
        if inside is not None and line.strip() and indent <= inside:
        if inside is not None:
        if known or most and MANY <= sum(x == t for x, _ in found):
        if listed.split()[:1] == ["*"]:
        if not agree:
        if not depth:
        if not old[file]["the verdict"].startswith("accepted"):
        if ours
        if path.endswith(".*")
        if shared and (not overload or t == VALUE):
        if sum(f.is_relative_to(folder) for f in files) > 1:
        if to is not None and text[m.start() : m.end()] == m[0]:
        indent = len(line) - len(line.lstrip())
        items = [
        items = dict.fromkeys(uses.get(home, []) + [c])
        items = re.sub(r"(?<![^\s,])\*(?![^\s,])", "«*»", braced) + listed
        known = set(uses.get(home, [])) & set(members)
        LIBRARIES["L"] = Path(folder)
        lines += [(path, written(path, items))] * bool(items)
        m = ANTT_DECL.match(line)
        most = free == used or len(free) >= max(6, 0.75 * len(used))
        names = " ".join(d.name for d in antt_decls(Path(folder, "A.antt")))
        names = [d.name for d in antt_decls(source(VALUES)) if f": {VALUE}\n" in d.text]
        names = filter(None, map(str.strip, items.split(",")))
        not run(list(dict.fromkeys(f.parent.resolve() / f.name for f in OPTIONS.files)))
        out[VALUE] = (VALUES, names)
        pass
        pass
        Path(folder, "A.antt").write_text(COLORS)
        Path(folder, "P").mkdir()
        Path(folder, "P/B.antt").write_text("use L.P.{Color}\n")
        Path(folder, "P/C.antt").write_text("use L.P.B.{Shade}\n")
        print(f"Unexpected result for:\n{before}It became:\n{after}")
        re.search(word(f"{item}.{m}"), code) for m in members
        results = [
        return brackets(text)
        return list(pool.map(lambda f: json.loads(antt("report", f).stdout), files))
        return True
        rf"(?<=[{{;])\s*(?:{NAME}|[.«»])+ =|^ +pub {NAME}+ :",
        self_test()
        shared = {x for x, y in chosen if y == c} - {t, VALUE}
        taken = {c for c in used - known if re.search(word(c), code)}
        text = text[:start] + text[end:].removeprefix(b",")
        to = new(m, code)
        used = {c for owner, c in found if owner == t}
        uses.setdefault(path * (items != ""), []).extend(
        uses[home] = sorted(
        {re.escape(f.relative_to(folder).with_suffix("").parts[0]) for f in below}
        | {"the verdict": report["verdict"]}
        }
       tidy.py [--root DIR] [--order NAMES] [--last NAME] [--values MODULE] FILE.antt...
    """antt does not report an unused type if a module has its name or its constructors are used."""
    """Drops the arrow between two named arguments."""
    """For each type brought in, the path that its constructors are brought from, and their names."""
    """Replaces each match in the code that spans no comment, unless `new` gives None."""
    """Rewrites `T.c` to `c`, and adds `c` to the names brought in."""
    """The code of the files below a module that name it other than on the way to a file below."""
    """The files that are put back, each with the declarations that would have changed."""
    """The names brought from each path, and under "" the modules."""
    """The text with its comments replaced by spaces."""
    """Whether every file was tidied."""
    """Whether nothing of the same term follows the bracket from start to end."""
    "none some zero suc true false inl inr yes no refl tt id min max pure".split()
    (
    (
    ("-- (a : A) → (b : B) → (\nx = 0\n", "-- (a : A) → (b : B) → (\nx = 0\n"),
    ("a = f (λ y. g y) x\n", "a = f (λ y. g y) x\n"),
    ("a = f x (λ y. g y)\n\nb = 0\n", "a = f x λ y. g y\n\nb = 0\n"),
    ("f : (a : A) → (b : B) → C\n", "f : (a : A) (b : B) → C\n"),
    ("f : {A : Type 0} {B : Type 0} → A\n", "f : {A B : Type 0} → A\n"),
    ("use L.A.{Color as C}\nx : C\n", "use L.A.{Color as C}\nx : C\n"),
    ("use L.A.{Color, Shade}\nmod B\n", "use L.A.{Color}\nmod B\n"),
    ("use L.A.{Color}\nx = 0\n", "x = 0\n"),
    ("use L.A.{Color}\nx = Color.red\n", "use L.A.{Color}\nx = Color.red\n"),
    ("use M.{* as s, a}\nc = s a\n", "from M use «*» as s, a\nc = s a\n"),
    ("use M.{\n  a,\n  b,\n}\nuse N.*\nc = a\n", "use N.*\nuse M.{a, b}\nc = a\n"),
    ("use M.{a}  -- why\nuse (N t).{b}\n", "use M.{a}  -- why\nuse (N t).{b}\n"),
    ("use M.{a}\nuse M.{b}\nc = a b\n", "use M.{a, b}\nc = a b\n"),
    )
    )
    )
    )
    )
    )
    )
    ),
    ),
    ]
    after = re.match(r"\s*(\S*)", code[end + 1 :])
    agree = False
    bare = {
    before = {f: f.read_text() for f in files}
    before = {f: f.read_text() for f in old}
    below = [f for f in folder.rglob("*.antt") if f != file]
    below = indent(code, end + 1 + after.start(1)) < depth + bool(in_block)
    binder = end and re.match(r"\s+[→({]", code[end + 1 :])
    blocks = ("{- use M -}", "{--\n--}", 'a = "--" {- b -}', "-- {-", 'a = "{-"')
    body = unqualify(brackets(USE.sub("", text[start.start() :])), uses, overload)
    changed = dict.fromkeys(files)
    chosen = set()
    code = blank(text)
    code = re.sub(
    code, drop = blank(text), set()
    decls, inside = [], None
    depth = 0
    depth = indent(code, start)
    depth, i = 0, m.start()
    done = len(old) == len(files)
    else {}
    end = closing(code.replace("{", "(").replace("}", ")"), m.end())
    file = library and library / (rest.replace(".", "/") + ".antt")
    file.write_text(EMPTIED.sub("", text.decode()))
    finally:
    finally:
    folder = file.parent if file.stem == "Lib" else file.with_suffix("")
    folder = ORDER.index(parts[1]) if parts[1:] and parts[1] in ORDER else len(ORDER)
    for before, after in wrong:
    for file in files:
    for folder in LIBRARIES.values():
    for folder, p in PROJECTS.items()
    for i in range(at, len(code)):
    for line in re.sub(r"--.*", "", file.read_text()).splitlines():
    for m in re.finditer(r"(?<=\s)\((?=do\b|λ )", code):
    for m in reversed(list(re.finditer(pattern, code))):
    for module, items in uses.items():
    for path, braced, listed, alias in USE.findall(text):
    for path, items in uses.items():
    for start, end in sorted((u["bytes"] for u in report["unused_use"]), reverse=True):
    for t, (home, members) in owners.items():
    for t, c in sorted(chosen):
    found = [(t, c) for t, c in found if c in owners.get(t, ("", ""))[1]]
    found = re.findall(rf"(?<!{NAME})(?<!\.)({NAME}+)\.({NAME}+)", code)
    from ..antt_lines import turned
    from antt_lines import turned
    if "name" in p
    if (VALUES, "") in uses[""]:
    if not source(path) or not item[0].isupper() or " as " in item:
    if not start:
    if OPTIONS.files
    if OPTIONS.self_test:
    in_block = not outer or re.search(r"\b(do|where) *$", outer[-1])
    inner = "|".join(
    inner = code[start + 1 : end]
    kind: str
    library = LIBRARIES.get(name)
    lines = [
    lines.sort(key=lambda line: place(line[0]))
    members = [m for d in antt_decls(source(path)) if d.name == item for m in d.members]
    members: list = field(default_factory=list)
    module = r"(?!\.)" * (path.split(".")[-1] == item)
    name = next((n for n, f in LIBRARIES.items() if f == folder), folder.name)
    name, _, rest = module.partition(".")
    name: str
    named = re.match(r"[({][^():{}]+ : ", code[i:])
    names = rf"(?<!{NAME}){re.escape(name)}(?!{NAME})(?!\.({inner})(?!{NAME}))"
    old = kernels(files)
    ours = parts[0] in LIBRARIES
    out = {}
    outer = re.findall(rf"^ {{0,{depth - 1}}}\S.*", code[:start], re.M) if depth else []
    owners = constructors(uses)
    p["name"]: folder / p.get("src", "src")
    paired = re.search(r"×\s*$", code[:i])
    parts = path.split(".")
    program = os.environ.get("ANTT", "antt")
    r"(?:\.\{([^{}]*)\}| use(?!\S)((?:(?! --).|\n(?= ))*)|( as \S+))?\n(?! )",
    r"(\s*)((?:instance |unfoldable |abbrev )*)pub (?:(data|record) )?(\S+)"
    r"^( *)(?:use (.*\{\s*\})?|from\s(?:(?!--| [:=] ).|\n(?=\1 ))*? use *(?:\n +)*)\n(?!\1 +\S)",
    r"^(?:use|from) (\S+?)"
    re.M,
    re.M,
    results += [(blocks, "11100", seen)]
    results += [(CUT, STAYS, EMPTIED.sub("", CUT)), (COLORS, "Color", names)]
    return " " if named and binder and not paired else None
    return "".join(c for i, c in enumerate(text) if i not in drop)
    return "," not in inner and (
    return "{-" in re.findall(r'"(?:\\.|[^"\\\n])*"|--.*|\{-', text)
    return (
    return [code for f in below if re.search(names, code := blank(f.read_text()))]
    return body
    return changed
    return decls
    return done and agree
    return f"from {path} use {', '.join(items)}\n"
    return file if file and file.exists() else None
    return len(re.match(" *", code[code.rfind("\n", 0, at) + 1 :])[0])
    return None
    return out
    return re.search(word(item) + module, code) or any(
    return re.sub(r"--.*", lambda m: " " * len(m[0]), text)
    return rf"(?<!{NAME})(?<!\.){re.escape(name)}(?!{NAME})"
    return subprocess.run(
    return text
    return text[: start.start()] + "".join(line for _, line in lines) + body
    return uses
    return {
    seen = "".join(str(int(has_a_block_comment(it))) for it in blocks)
    sorts = r"\{([^{}:]+) : Type 0\}\s+\{(?=[^{}:]+ : Type 0\})"
    start = USE.search(text)
    starts = re.fullmatch(r"(?!then$|else$|in$)\w.*|[|\]]|", after[1])
    sys.exit(
    sys.exit(bool(wrong))
    text = file.read_bytes()
    text = outside_comments(r"(?<= )\(hlevel\)", lambda m, _: "hlevel", text)
    text = outside_comments(r"(?<=[})])\s+→ (?=[({][^():{}]+ : )", telescope, text)
    text: str = ""
    try:
    try:
    uses = read_uses(text)
    uses = {"": []}
    while i and (i == m.start() or depth):
    while inner != (inner := re.sub(r"\([^()]*\)", "", inner)):
    while text != (text := outside_comments(sorts, lambda m, _: f"{{{m[1]} ", text)):
    with tempfile.TemporaryDirectory() as folder:
    with ThreadPoolExecutor(8) as pool:
    wrong = [(a, got) for a, b, got in results if turned(got) != turned(b)]
    {
    }
    }
    }
  --last    a folder whose imports come after the others
  --order   libraries, then folders, in the order their imports should come
  --root    the folder that holds the projects being tidied (default: the current one)
  --values  a module whose definitions of its own type are treated as constructors
"""
"""Tidies antt files without changing what antt's kernel checks.
# a line that brings nothing once its unused names are cut out
# Bare, these would be read as the library's.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# what is left of lines whose unused names are cut out, and what stays of it
#!/usr/bin/env python3
)
)
)
)
)
@dataclass
]
ANTT names the program. The status is 1 if a file was left as it was.
ANTT_DECL = re.compile(
class Decl:
COLORS = "pub from M use a\npub data Color : Type 0 where\n  red green : Color\n"
CUT = "use \nuse M.{\n}\nfrom M use \nfrom M t use\n    \nfrom N use\n    a\nfrom O use b\nuse \nfrom x = y  -- what we use\n"
def antt(command, file):
def antt_decls(file):
def blank(text):
def brackets(text):
def closing(code, at):
def constructors(uses):
def ends(code, start, end):
def has_a_block_comment(text):
def indent(code, at):
def kernels(files):
def needed(path, item, code):
def outside_comments(pattern, new, text):
def place(path):
def prune(file, report):
def read_uses(text):
def reports(files):
def run(files):
def self_test():
def source(module):
def takers(file):
def telescope(m, code):
def tidied(text, overload, below=()):
def tidy(files, old, overload):
def unqualify(body, uses, overload):
def word(name):
def written(path, items):
Drops needless brackets, writes much-used constructors without their type, gives each module one
EMPTIED = re.compile(
EXAMPLES = [
except ImportError:  # run by its path
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
if __name__ == "__main__":
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
is one with a block comment. Only the named files are checked again, so name a module's children with it.
LIBRARIES = {
LIBRARY = set(
list of names and runs `antt fmt`. A file whose kernel terms would change is left as it was, and so
MANY = 3
NAME = r"[^\s(){}⦃⦄.;,«»]"
options = argparse.ArgumentParser(usage=__doc__)
OPTIONS = options.parse_args()
options.add_argument("--last")
options.add_argument("--order", default="")
options.add_argument("--root", type=Path, default=Path())
options.add_argument("--self-test", action="store_true")
options.add_argument("--values", default="")
options.add_argument("files", nargs="*", type=Path)
ORDER = OPTIONS.order.split()
PROJECTS = (
STAYS = "from N use\n    a\nfrom O use b\nfrom x = y  -- what we use\n"
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TODO: remove this tool when antt tidies by itself.
try:
Usage: tidy.py --self-test
USE = re.compile(
VALUES, VALUE = OPTIONS.values, OPTIONS.values.rpartition(".")[2]
}
