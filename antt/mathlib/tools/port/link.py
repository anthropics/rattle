












































                            return ".".join([name, *path.split(".")[k:]])
                        if name := has.get(".".join(named[:i] + steps[:k])):
                    for k in range(len(steps), 0, -1):
                    has.setdefault(".".join([*named, here]), kept)
                    leaf = name + f" as {kept}" * (kept != name)
                    out[n] += f"{m[1]}from {'mathlib.' * ours}{file} use {leaf}\n"
                "link.py: SRC must be a copy of TOP/src with Base in it, because flat rewrites SRC/Base in place"
                # A line that imports from a block of this file is left out, as the block is, and so is an unlisted name in a named block.
                continue
                d[k] = once(linked(d[k], kept), d["uses"] + d["term_uses"])
                f"link.py: names/ lists the module {whole}, but neither src nor coded/src has a file for it"
                file, name = key[far, there] if ours else (m[2], there)
                for i in range(len(named) * (path == word[0]), -1, -1):
                has[f"{head}{m[len(far) :]}.{x}".lstrip(".")] = kept.lstrip(".")
                if not near and (kept := has.get(".".join([*named, here]))):
                if ours or not named:
                kept = f"{head}.{name}" if far == file else name
                kept = name if ours and (file != far or here == there) else here
                module = row[2:]
                ours = (far, there) in key
            "".join(b[2] for b in around),
            )
            )
            [b[1] for b in around if b[1] not in ("_", "Root")],
            around, at = [*around, (at, block[1], block[0])], -1
            around, at = [b for b in around if b[0] < depth], depth
            at < 0 or depth < at or depth == at and (alone or LINE.match(line))
            d[k] = [use(*u) for u in d[k]]
            d[k] = f"unfolding {unfolds[d['name']]}\n{rest}"
            far = inner if near else m[2].removeprefix("mathlib.")
            for there, *_, here in (x.split() * 2 for x in leaves if x.strip()):
            found.append([around, ""])
            has.setdefault(".".join(path), "-".join(path))
            if d.get(k):
            if file == file_of(top, far) and (m + ".").startswith(far + "."):
            if path != word[0] or steps[0] not in bound and word.start() not in labels:
            if row.startswith("# "):
            inner = ".".join([module, *named, m[2]])
            k = "term" if d.get("term") else "body"
            last = written.rsplit(".", 1)[-1]
            lean *= base or path.stem != "Base"
            lean, written, there, key = (row + "\t" * 3).split("\t")[:4]
            leaves = ESCAPE.sub("", m[3]).split(",")
            module = ".".join(path.relative_to(out).with_suffix("").parts)
            n for d in map(json.loads, f) for n in [d["name"], *d.get("names", [])]
            name, home, *there = use(parts[k], "ml." + home)
            near = any((x + ".").startswith(inner + ".") for x, _ in key)
            opened(d, unfolds["*"])
            out.setdefault(n, indent(TOKEN.sub(turned, code), " " * depth))
            out[n] = ""
            own.update(pool.map(declared, files))
            path = [*named, ESCAPE.sub("", HEAD.match(text)[1])]
            path = word[0].removeprefix("Root.")
            path.write_text(flat(top, path, module), "utf-8")
            pool.map(link, files, chunksize=1)
            print(f"{n:8} {kind}")
            rest = re.sub(r"\Aunfolding.*\n( .*\n)*", "", d[k])
            return ".".join([home, *(there or [name]), *parts[k + 1 :]])
            return path
            return whole(found) if found[1] else found[0]
            steps = ESCAPE.sub("", path).split(".")
            sys.exit(
            sys.exit(
            text,
            yield lean, key or written.replace(".", "-"), module, there or last
            {r[0] for r in rows(top, base=True) if r[2]} - {r[0] for r in held} - {""}
        # A name in a block that no table lists is joined to the block's name by a dash.
        # A text that was written anew may equal Lean's only when more names unfold.
        # Every instance is written out, so none is looked up.
        # The translator may look for a name in the module above its file.
        (
        )
        )
        ):
        alone = line == "\n" or LINE.match(found[-1][1])
        binds = (m[m.lastindex] for m in BINDS.finditer(around + code))
        block = BLOCK.match(code)
        bound = set(TOKEN.findall(" ".join(binds)))
        code = dedent(text)
        d["sig"] = d["sig"].removeprefix("abbrev ")
        d["sig"] = d["sig"].removeprefix("instance ")
        d[k] = f"unfolding {names}\n{d[k]}"
        def turned(word):
        depth = len(line) - len(line.lstrip(" "))
        depth = len(text) - len(text.lstrip(" ")) - 2 * len(named)
        files = sorted(Path(out, "draft").glob("*.jsonl"))
        for (m, x), (file, name) in key.items():
        for around, text in parts(re.sub(r" +-- .*", "", path.read_text("utf-8")))
        for k in ("sig", "body", "term"):
        for k in ("uses", "term_uses"):
        for kind, n in Counter(r[2] for r in held).most_common():
        for path in Path(out, "Base").rglob("*.antt"):
        for row in path.read_text("utf-8").splitlines()[1:]:
        for src, name in (("src", module), ("coded/src", module.partition("Base.")[2]))
        found[-1][1] += line
        hand.update(((r[0].rpartition(".")[0], r[1]), r[2:]) for r in by_hand(top))
        hand.update((r[:2], r[2:]) for r in by_hand(top))
        held = [row.split("\t") for row in text.splitlines()]
        home = ".".join(parts[:k])
        if "*" in unfolds and not d["name"].startswith("held-type-"):
        if "." not in module:
        if at >= 0 and (block := BLOCK.fullmatch(found[-1][1])):
        if d["name"] in unfolds:
        if found[1] or found[0] in kept:
        if line != "\n" and (
        if m := IMPORT.fullmatch(text.strip()):
        if named and not LINE.match(text):
        if not block or block[1] == "_":
        if not Path(out, "Base").is_dir() or Path(out).samefile(Path(top, "src")):
        if parts[k] in own.get(home, ()) or parts[k] in index:
        index.update((r[1], r[2:]) for r in rows(top) if usable(r))
        jobs = int(os.environ["TR_THREADS"])
        kept = {place.get(w, w): w for w in reversed(words)}
        kept = {u[0] for u in d["uses"] + d["term_uses"]} | own[module]
        labels = {m.end() for m in LABEL.finditer(code)}
        made = (r for r in rows(top) if usable(r) and not BY_HAND.match(r[2]))
        module = ""
        module = json.loads(next(f))["module"]
        module = module[: module.rindex(".")]
        module, there = hand.get((module, name), (module, name))
        module, there = index[name]
        named = {place.get(w, w) for w in found[0].split()}
        out.append(json.dumps(d, ensure_ascii=False))
        Path("unheld.txt").write_text("".join(n + "\n" for n in sorted(rest)), "utf-8")
        Path(top, src, name.replace(".", "/") + ".antt").exists()
        print(f"{len(rest):8} not compared; unheld.txt lists them")
        rest = (
        return
        return " ".join([found[0], *(n for n in names.split() if n not in named)])
        return " ".join(w for w in words if w in kept.values())
        return [name, "proof." + module]
        return [name, home]
        return module, {
        return PATH.sub(whole, text)
        return WORD.sub(lambda w: spelling.get(w[0], w[0]), found[0])
        spelling.update(table(top, "spelling"))
        sys.exit(__doc__)
        sys.stdout.write(Path(top, "names/labels.tsv").read_text("utf-8"))
        sys.stdout.writelines(f"{r[0]}\t{r[1]}\n" for r in rows(top) if r[0])
        sys.stdout.writelines(r[1] + "\n" for r in made)
        text = Path(out, "held.tsv").read_text("utf-8")
        unfolds.update(table(top, "unfold"))
        with get_context("fork").Pool(jobs) as pool:
        with get_context("fork").Pool(jobs) as pool:
        words = found[0].split()
        }
    """A name by its whole path, perhaps with fields after it."""
    """Adds to what unfolds in d the names that it lacks. A proof stops being an abbrev so that it can have an `unfolding` line; an abbrev definition or a mutual block doesn't get one."""
    """Lean's name or nothing, the translator's name, the module, and the name there.
    """The file, the translator's name, the module and the name there, for what is written by hand."""
    """The imports, heads of blocks and declarations of a file, each with the blocks around it."""
    """The library declares the name. A field (.label) has no function of the form that the translator calls."""
    """The module without the names of blocks at its end."""
    """The text of one module of Base in the translator's spelling, with no named blocks."""
    """The text with its paths rewritten, and with binders and labels spelled the American way, as in the library."""
    """The text with no declaration twice in a list of what unfolds. The library may have one declaration for two names."""
    # Maps each way to write a name (whole path, path in this file, path after an imported module) to the translator's name.
    # The files of Base.Prop and Base.Sets are in coded/src.
    ):
    ]
    around, found, at, alone = [], [], -1, True
    d["sig"], d[k] = (UNFOLD.sub(line, d[x]) for x in ("sig", k))
    def line(found):
    def line(found):
    def name(found):
    elif name in own.get(module, ()) or name not in index:
    elif what == "drafts":
    elif what == "flat":
    elif what == "has":
    elif what == "held":
    else:
    else:
    for d in map(json.loads, lines):
    for head, far in [("", module), *((m[3] or m[2], m[1] + m[2]) for m in used)]:
    for k in range(len(parts) - 1, 0, -1):
    for line in text.lstrip("\n").splitlines(keepends=True):
    for n, (named, _, text) in enumerate(found):
    for n, (named, around, text) in enumerate(found):
    for path in sorted(Path(top, "names").glob("[A-Z]*.tsv")):
    found = [
    has = {f"mathlib.{m}.{x}": name for (m, x), (_, name) in key.items()}
    head, *lines = path.read_text("utf-8").splitlines()
    if BY_HAND.match(module):
    if d["kind"] != "def":
    if module == home:
    if not d.get(k):
    if not d[k].startswith("unfolding") and not NO_LINE.match(d["sig"]):
    if spelling.keys().isdisjoint(WORD.findall(text)):
    if what == "names":
    In the tables, a line "# MODULE" stands before the rows of each module.
    k = "term" if d.get("term") else "body"
    key = {(m, ESCAPE.sub("", x)): (file, name) for file, name, m, x in by_hand(top)}
    made = (r for r in rows(top) if usable(r) and BY_HAND.match(r[2]))
    main(*sys.argv[1:])
    module = home.removeprefix("ml.")
    module, out = json.loads(head)["module"], [head]
    out = {}
    parts = found[1][1:].split(".")
    path.write_text("\n".join(out) + "\n", "utf-8")
    place = {u[0]: f"{u[1]}.{u[2] if u[2:] else u[0]}" for u in uses}
    place = {u[0]: f"{u[1]}.{u[2] if u[2:] else u[0]}" for u in uses}
    r" *(?:(?:instance|pattern|unfoldable|abbrev|axiom|pub|data|record|ruleset) )*(\S+)"
    r"(?<![^\s(])(unfolding(?: \S+|\n {4,}\S+)+|unfold(?:\s+\S+)+?(?=\s+in\s))"
    r"[({⦃]([^(){}⦃⦄:=]+)\s:\s|λ\s([^λ]*?)\.\s|\blet (.*?) [=:]\s|[\[|] (.*?) ↦|^ +(.*?) :\s"
    r"|^ *(?!pub |ruleset |unfold)\S+ ((?:[^:={⦃\n]|[{⦃].*?[}⦄])*?) =\s",
    re.M,
    return "".join(out[n] for n in sorted(out))
    return "proof" + found[1]
    return [(file_of(top, r[2]), *r[1:]) for r in made]
    return [name, "mathlib." + module] + [there] * (there != name)
    return [row.split("\t") for row in text.splitlines()]
    return found
    return module
    return NAME.sub(name, text)
    return row[2] and not row[3].startswith(".")
    return UNFOLD.sub(line, text) if len(set(place.values())) < len(place) else text
    text = Path(top, f"names/{name}.tsv").read_text("utf-8")
    text = PREFIX.sub("smc", text)
    The translator has its own table for Base, so Lean's names for Base are left out unless asked for."""
    used = filter(None, (MODULE.fullmatch(text) for *_, text in found))
    uses = d["uses"] + d["term_uses"]
    while not any(
    whole = module
    with open(path, encoding="utf-8") as f:
  link.py drafts TOP OUT   points the drafts in OUT/draft at the library
  link.py flat TOP SRC     rewrites the copy of Base in SRC into the translator's spelling, with no named blocks
  link.py has TOP          prints the translator's names of what the library declares outside Base
  link.py held TOP OUT     counts what OUT/held.tsv says was compared with Lean, and lists the rest in unheld.txt
  link.py names TOP        prints the translator's name for each Lean name, and the labels of records
"""
"""Joins the translator's names to the library's, by the tables in TOP/names.
# Before N, the library writes the prefix sc of a binder as smc.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# What a declaration binds: binders with a type, λ, let, branches, fields and helpers, the left side of a clause.
#!/usr/bin/env python3
)
)
)
@cache
@cache
BINDS = re.compile(
BLOCK = re.compile(r" *(?:pub )?mod (\S+)(?:|\s.*)\swhere\n", re.S)
BY_HAND = re.compile(r"(Base|SolverAdapter|Link)\b")
def by_hand(top):
def declared(path):
def file_of(top, module):
def flat(top, path, module):
def link(path):
def linked(text, kept):
def main(what, top, out=None):
def once(text, uses):
def opened(d, names):
def parts(text):
def rows(top, base=False):
def table(top, name):
def usable(row):
def use(name, home):
def whole(found):
ESCAPE = re.compile("[«»]")
from collections import Counter
from functools import cache
from multiprocessing import get_context
from pathlib import Path
from textwrap import dedent, indent
HEAD = re.compile(
if __name__ == "__main__":
IMPORT = re.compile(r"((?:unfoldable |pub )*)from (\S+) use(.*)", re.S)
import json
import os
import re
import sys
LABEL = re.compile(r"(?:[{⦃;] *|\n +)(?=\S+ =\s)")
LINE = re.compile(r" *(--|(unfoldable |pub )*(mod|from|use|infix.?) )")
MODULE = re.compile(r"use mathlib\.(\S+?)([^\s.]+)(?: as (\S+))?\s*")
NAME = re.compile(PATH.pattern + r"|[^\s.(){}⦃⦄;,]+")
NO_LINE = re.compile(r"(\w+ )*?(abbrev|mutual)\s")
own, index, hand, spelling, unfolds = {}, {}, {}, {}, {}
PATH = re.compile(r"(?<![^\s({⦃;,])ml((?:\.[^\s.(){}⦃⦄;,]+){2,})")
PREFIX = re.compile(r"(?<![\w'-])sc(?=N(?![^\W\d₀-₉]|-))")
The translator calls its own library ml. After this, what the drafts declare is in proof, and the rest in mathlib.
TOKEN = re.compile(r"--.*|[^\s(){}⦃⦄;,]+")
UNFOLD = re.compile(
WORD = re.compile(r"[A-Z]?[a-z]{3,}|[A-Z]{4,}(?![a-z])")
