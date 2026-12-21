#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Find names and instances of the library.

find.py NAME...              the import line and the statement of each name, Lean's or this library's
find.py -p REGEX...          the names that match each pattern
find.py -w WORD...           the declarations whose statement or block has each word
find.py -i CLASS [WORD...]   the instances of a class whose type has each word, and the sets that hold them
find.py -i _ WORD...         the same, of any class
find.py -s [SET...]          the sets of instances, or the members of those named
find.py -H FILE [NAME...]    the lines that FILE's header lacks, for its names and each NAME (sets, instances)
find.py -S STATEMENT         a ruleset of the lemmas in the sets for simp that may fit; give the binders too

A WORD is a name, Lean's or this library's, or an operator: Finset.card, ♯, ≃ₗ, ℝ≥0∞.
Words match by their last part, so Finset.card also finds Nat.card.
-H also lists lines that may not mean what they seem to. For a class that FILE binds at a library type (⦃s : Semigroup ℝ⦄),
it imports the instances that lead to simpler classes, so antt reports a clash instead of ignoring the binder.
Beside a dilation of sets that FILE imports, it imports the sumset, so antt refuses n • s.
ANTT names antt's folder, if it isn't where antt-project.json mounts it.
-S reads the whole library once, and keeps its index in ~/.cache/mathlib-antt (or under XDG_CACHE_HOME).
"""

import hashlib
import json
import os
import re
import sys
from collections import defaultdict
from contextlib import suppress
from functools import cache
from itertools import pairwise, takewhile
from multiprocessing import Pool
from pathlib import Path
from string import ascii_uppercase

ROOT = Path(__file__).resolve().parent.parent
MARKS = "instance|instances|pattern|unfoldable|abbrev|axiom|pub|record|data|ruleset"
DECL = re.compile(rf" *((?:(?:{MARKS}) )+)([^\s{{(]+)")
BLOCK = re.compile(r" *(?:pub )?mod(?:ule)? (\S+)")
USE = re.compile(
    r"^((?:unfoldable |pub )*)(?:use (\S+?)\.\{([^}]*)\}|from (\S+) use((?:.|\n )*))",
    re.M,
)
WORD = re.compile(r"[^\s(){}⦃⦄,;]+")
OTHER = {
    "aliases",
    "casts",
    "fields",
    "instances",
    "labels",
    "levels",
    "noinst",
    "notation",
}
OTHER |= {"defaults", "open", "renamed", "renamed-later"}
OTHER |= {"spelling", "unfold", "Unwritten"}
KEYWORDS = set(MARKS.split("|")) | set(
    """module mod where use from open as unfold unfolding mutual infix infixl infixr elim let
    in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com at with depth rw simp search grw cc omega grind
    hlevel assumption reify grind_qf steps only""".split()
)
# The paths under Base that lead into the library coded
CODED = re.compile(r"^mathlib\.Base\.(?=(Prop|Sets)\b)")
HELPER = re.compile(r"\._|match_\d|proof_\d|-cast(_|$)|-via_|lemma_\d")
INNER = re.compile(r".*'|late_.*_steps")
VARIABLE = re.compile(r"[^\W\d_][₀-₉']*")


# On types these are std.Logic.Iff's; the library's Iff-rfl and its kin are for codes (El a).
PLAIN_IFF = {f"Iff.{n}": n for n in ("rfl", "symm", "trans")}


def rows(path):
    """The rows of a table, each behind the module that the last '# M' line names."""
    module = ""
    for line in path.read_text("utf-8").split("\n")[1:] if path.exists() else []:
        if line.startswith("# "):
            module = "mathlib." + line[2:]
        elif line:
            yield [module, *line.split("\t"), "", "", ""]


def brought(text):
    """(marks, module, name there, name here) for each name on a header's lines."""
    for m in USE.finditer(text):
        for leaf in (m[3] or m[5] or "").split(","):
            if words := leaf.split():
                yield m[1], m[2] or m[4], words[0], words[-1]


@cache
def roots():
    mounts = json.loads((ROOT / "antt-project.json").read_text("utf-8"))["mounts"]
    if antt := os.environ.get("ANTT"):
        lib = Path(antt).resolve() / "lib"
        mounts = {k: f"{lib}{v.rpartition('lib')[2]}" for k, v in mounts.items()}
    found = {k: ROOT / v / "src" for k, v in mounts.items()}
    if not found["std"].is_dir():
        if antt:
            sys.exit(f"find.py: ANTT isn't antt's folder: {found['std']} is missing")
        sys.exit(f"find.py: {found['std']} is missing; name antt's folder in ANTT")
    return found | {"mathlib": ROOT / "src", "coded": ROOT / "coded/src"}


def sources(below=""):
    """The files of the library under a folder, with those of the library coded."""
    coded = (f for f in (ROOT / "coded/src").rglob("*.antt") if f.stem != "Lib")
    return [*(ROOT / "src" / below).rglob("*.antt"), *coded]


def module_of(file):
    """The parts of the name under which users import the file."""
    if file.is_relative_to(ROOT / "src"):
        return "mathlib", *file.relative_to(ROOT / "src").with_suffix("").parts
    parts = file.relative_to(ROOT / "coded/src").with_suffix("").parts
    return "mathlib", "Base", *parts


@cache
def place(module):
    """The file of a module, and the named blocks in it that lead to the module."""
    top, *path = CODED.sub("coded.", module).split(".")
    for n in range(len(path) * (top in roots()), 0, -1):
        file = roots()[top].joinpath(*path[:n]).with_suffix(".antt")
        if file.exists():
            return file, path[n:]
    return None, []


def declarations(file):
    """(named blocks, name, marks, line, lines of the blocks around, lines of the statement)"""
    lines, around, fields = file.read_text("utf-8").split("\n"), [], None
    for n, line in enumerate(lines):
        depth = len(line) - len(line.lstrip())
        if not line.strip() or line[depth:].startswith("--"):
            continue
        if fields is not None and depth > fields:
            continue
        fields = depth if re.match(rf" *(?:(?:{MARKS}) )*record ", line) else None
        while around and around[-1][0] >= depth:
            around.pop()
        block, decl = BLOCK.match(line), DECL.match(line)
        if not (block or decl and "pub" in decl[1].split()):
            continue
        end = n + 1
        while (
            end < len(lines)
            and lines[end].startswith(" " * (depth + 1))
            and not (block and lines[end - 1].endswith("where"))
        ):
            end += 1
        if block:
            around.append((depth, block[1], lines[n:end]))
        else:
            named = [b[1] for b in around if b[1] != "_"]
            yield (
                named,
                decl[2],
                decl[1].split(),
                n + 1,
                [b[2] for b in around],
                lines[n:end],
            )


@cache
def declared(file):
    return {(".".join(d[0]), d[1]): d for d in declarations(file)}


def declaration(module, there):
    file, blocks = place(module)
    return file and declared(file).get((".".join(blocks), there))


def within(module):
    """The text of a module: its file, or what the file's blocks of that name hold."""
    file, blocks = place(module)
    text = file.read_text("utf-8") if file else ""
    for name in blocks:
        head = rf"^(?:pub )?mod {re.escape(name)} where\n((?:  .*\n|\n)*)"
        text = re.sub("(?m)^  ", "", "".join(re.findall(head, text, re.M)))
    return text


def origin(module, there):
    """Where a name that a module passes on is declared."""
    for _ in range(5):
        file, blocks = place(module)
        if not file or declaration(module, there):
            break
        text = within(module)
        if f"\n  {there} : " in text:
            break
        far = [b[1:3] for b in brought(text) if b[0] and b[3] == there]
        below = [] if blocks else file.with_suffix("").glob("*.antt")
        far += [(f.stem, there) for f in below if ("", there) in declared(f)]
        if not far:
            break
        whole = far[0][0].split(".")[0] in (*roots(), "Prim")
        module, there = far[0][0] if whole else f"{module}.{far[0][0]}", far[0][1]
    return module, there


def unfolds(module, there):
    """Whether the module lets a file unfold the name."""
    if d := declaration(module, there):
        return "unfoldable" in d[2]
    return any("unfoldable" in b[0] for b in brought(within(module)) if b[3] == there)


@cache
def gathers():
    """Whether the library's headers have blocks that gather the names T.x."""
    text = (ROOT / "src/Data/Finset/Card.antt").read_text("utf-8")
    return bool(re.search(r"^(pub )?mod [A-Z]\S* where$", text, re.M))


@cache
def table():
    """Rows (Lean's name, name here, module, name there), and the rows by each of their names."""
    found = [("", name, module, name) for name, (module, *_) in sets().items()]
    for path in sorted((ROOT / "names").glob("*.tsv")):
        if path.stem not in OTHER:
            for module, lean, here, there, *_ in rows(path):
                there = there or here[here.rfind(".") + 1 :]
                if not gathers() and "." not in there:
                    here = here.replace(".", "-")
                if path.stem == "Base" and here in prelude():
                    module, there = prelude()[here][:2]
                found.append((lean, here, module, there))
    readme = ROOT / "names/README.md"
    text = readme.read_text("utf-8") if readme.exists() else ""
    given = re.findall(r"^\| `(.+?)` \| `(.+?)` \| `(.+?)` \|", text, re.M)
    found += [(lean, here, module, here.split(".")[-1]) for lean, here, module in given]
    for file in sorted((ROOT / "src/Rules").glob("*.antt")):
        module = "mathlib.Rules." + file.stem
        found += [("", d[1], module, d[1]) for d in declarations(file)]
    for file in sorted(roots()["std"].rglob("*.antt")):
        module = ".".join(
            ("std", *file.relative_to(roots()["std"]).with_suffix("").parts)
        )
        above = file.parent.with_suffix(".antt")
        if above.exists() and f"\nmod {file.stem}\n" in "\n" + above.read_text("utf-8"):
            module = module[: module.rfind(".")]
        end = 0
        for _, name, marks, line, _, lines in declarations(file):
            if line >= end:
                end = line + len(lines)
                made = re.findall(r"^  (\S+) :", "\n".join(lines), re.M)
                found += [("", n, module, n) for n in [name, *made * ("data" in marks)]]
    by_lean, by_name = defaultdict(list), {}
    for row in sorted(found, key=lambda r: bool(HELPER.search(r[0]))):
        by_lean[row[0]].append(row)
        by_name.setdefault(row[1].replace(".", "-"), row)
    for name, (module, there, _) in prelude().items():
        if not (row := by_name.get(name, "-"))[0] and row[2:] != (module, there):
            by_name[name] = ("", name, module, there)
    return found, by_lean, by_name


@cache
def defaults():
    """For the module and name of each definition that fills in Lean's default arguments: Lean's name, and the term."""
    found = rows(ROOT / "names/defaults.tsv")
    return {("mathlib." + r[2], r[3]): (r[1], r[6]) for r in found}


def bare(name):
    return re.sub(r"[-_.]", "", name).lower()


@cache
def loose():
    """The rows by their names here, without dashes, dots, underscores and capitals."""
    found = {}
    for row in table()[0]:
        found.setdefault(bare(row[1]), row)
    return found


@cache
def moved():
    """The new module for each module that has changed."""
    found = rows(ROOT / "names/renamed.tsv")
    return {f"mathlib.{r[1]}": f"mathlib.{r[3]}" for r in found if r[3] and not r[2]}


def module_now(path):
    """A whole path, with the module at its head as it is called now."""
    parts = path.split(".")
    for n in range(len(parts), 1, -1):
        if new := moved().get(".".join(parts[:n])):
            return ".".join([new, *parts[n:]])
    return path


@cache
def renamed():
    """The new name for each name that has changed, by the old one with dashes for its dots."""
    here, found = {r[2:]: r[1] for r in table()[0]}, {}
    files = (ROOT / "names/renamed.tsv", ROOT / "names/renamed-later.tsv")
    listed = [r[1:6] for file in files for r in rows(file) if r[2]]
    made = {(r[0], r[1].split(".")[1]) for r in listed if "." in r[1]}
    for module, name, after, there, written in listed:
        # Skip a constructor's bare row, which has a Type.con row too, and Names.*, which only re-exports.
        if (module, name) not in made and not module.startswith("Names."):
            new = here.get(("mathlib." + after, there), written)
            tail = ".".join([*place("mathlib." + after)[1], there])
            top = new.removesuffix(tail) * new.endswith(tail)
            depth = len(place(module_now("mathlib." + module))[1])
            old = top + ".".join([*module.split("."), name][-depth - 1 :])
            found.setdefault(old.replace(".", "-"), new)
    return found


def now(word):
    """The word's new name, or the word."""
    _, by_lean, by_name = table()
    dashed = word.replace(".", "-")
    kept = word in by_lean or by_name.get(dashed, "--")[1] == word
    return word if kept else renamed().get(dashed) or module_now(word)


def turned(words):
    for word in words:
        if now(word) != word:
            print(f"-- {word} is now {now(word)}")
    return [now(word) for word in words]


@cache
def twins():
    """The names here, grouped by their spelling without dashes, dots, underscores and capitals."""
    found = defaultdict(list)
    for name in sorted({row[1] for row in table()[0]}):
        found[bare(name)].append(name)
    return found


@cache
def prelude():
    """What two much-used modules pass on: module, name there, and the module that passes it."""
    found = {}
    for through in ("mathlib.SolverAdapter.Calls", "mathlib.Prelude.Base"):
        file, inner = place(through)
        for _, module, there, here in brought("" if inner else file.read_text("utf-8")):
            found[here] = (module, there, through)
    return found


@cache
def sets():
    """Each set of instances: its module, its members, and where the module has them from."""
    found = {}
    for file in sorted((ROOT / "src/Instances").rglob("*.antt")):
        text = file.read_text("utf-8")
        far = {here: (module, there) for _, module, there, here in brought(text)}
        for name, body in re.findall(
            r"^pub instances (\S+) =\s*\(([^)]*)\)", text, re.M
        ):
            above = ROOT / "src/Instances" / file.name
            passed = above.exists() and name in WORD.findall(above.read_text("utf-8"))
            home = file.stem if passed else f"{file.parent.name}.{file.stem}"
            found[name] = (f"mathlib.Instances.{home}", WORD.findall(body), far)
    return found


def members(name):
    for m in sets()[name][1]:
        yield from members(m) if m in sets() else [m]


@cache
def inside(name):
    """A set and the sets that it holds, at any depth."""
    return {name}.union(*(inside(m) for m in sets()[name][1] if m in sets()))


def whole(name):
    """Whether a file can use the set alone."""
    return name.startswith("all_") or name == "real_analysis"


def holders(direct):
    """The sets that name an instance, behind the smallest whole sets that hold them."""
    above = [s for s in sets() if whole(s) and inside(s) & {*direct}]
    least = [s for s in above if inside(s) & {*above} == {s}]
    shown = [s for s in direct if s not in least and not INNER.fullmatch(s)]
    rest = [f"{s} ({sets()[s][0]})" for s in shown]
    return "; ".join([", ".join(least) or "in no all_ set", *rest]) if direct else ""


def item(row):
    """The module and the name to import for a row: a field or a constructor comes with its type."""
    _, here, module, there = row
    if prelude().get(here, ())[:2] == (module, there):
        return prelude()[here][2], here
    if there.startswith("."):
        return item(table()[2][here[: here.rfind(".")].replace(".", "-")])
    return module, there.split(".")[0]


def show(name):
    _, by_lean, by_name = table()
    if name in PLAIN_IFF:
        print(
            f"{name}: for types, write `use std.Logic.Iff`. For codes (El a), the library has:"
        )
    for _, old, _, new, *_ in rows(ROOT / "names/aliases.tsv"):
        if old == name:
            print(f"{old}: Lean's {new}")
            name = new
    hits = list(by_lean.get(name, []))
    if (row := by_name.get(name.replace(".", "-"))) and row[2:] not in [
        h[2:] for h in hits
    ]:
        hits.append(row)
    for _, lean, label, owner, module, *_ in rows(ROOT / "names/fields.tsv"):
        if lean == name and not hits:
            print(f"{name}: `{label}` of `{owner}`")
            hits = [
                by_name.get(
                    owner.replace(".", "-"), ("", owner, "mathlib." + module, owner)
                )
            ]
    for file in sources("Base") if hits else []:
        module = ".".join(module_of(file))
        block, _, last = name.rpartition(".")
        module += f".{block}" * bool(block)
        if (block, last) in declared(file) and module not in [h[2] for h in hits]:
            hits.append(("", name, module, last))
    if not hits and name in prelude():
        hits = [("", name, *prelude()[name][:2])]
    if not hits and bare(name) in loose():
        hits = [loose()[bare(name)]]
    if not hits:
        print(f"{name}: no such name; nearest:")
        tail = re.escape(name.split(".")[-1])
        near = pattern(rf"(?i)(^|[.-]){tail}'?$", most=8)
        if near := near or pattern("(?i)" + tail, most=8):
            return near
        parts = set(re.split("[._-]", name.lower()))
        alike = [r for r in table()[0] if r[0] and not HELPER.search(r[0])]
        alike = [r for r in alike if parts & set(re.split("[._]", r[0].lower()))]
        alike.sort(key=lambda r: len(parts ^ set(re.split("[._]", r[0].lower()))))
        return print(
            "\n".join(f"{r[0]}\t{r[1]}\t{r[2]}" for r in alike[:8]) or "-- none"
        )
    for row in [r for r in hits if r[2:] in defaults()]:
        hits = list(dict.fromkeys([row, *hits, *by_lean[row[0]]]))
    for row in hits:
        print(f"{row[0] or row[1]}: {row[1]}")
        module, there = item(row)
        alias = f" as {row[1]}" * (
            not gathers() and there != row[1] and "." not in row[3]
        )
        print(f"from {module} use {there}{alias}")
        module, there = origin(*(row[2:] if "." not in row[3] else item(row)))
        if d := declaration(module, there):
            print(f"-- {place(module)[0]}:{d[3]}")
            print("\n".join([line for block in d[4] for line in block] + d[5][:60]))
            if len(d[5]) > 60:
                print(f"-- and {len(d[5]) - 60} more lines")
        else:
            print("-- a constructor, or one of antt's primitives")
        if row[1] in sets():
            print("-- " + " ".join(sorted(set(members(row[1])))))
        if row[2:] in defaults():
            print(f"-- short for {defaults()[row[2:]][1]}")
        print()


def pattern(*patterns, most=200):
    found = [r for r in table()[0] if not HELPER.search(r[0] + " " + r[1])]
    for p in map(re.compile, patterns):
        found = [r for r in found if p.search(r[0]) or p.search(r[1])]
    for lean, here, module, _ in found[:most]:
        print(f"{lean or '-'}\t{here}\t{module}")
    if len(found) > most:
        print(f"and {len(found) - most} more")
    return found


# How a file writes a name that one of its blocks hides.
HIDDEN = re.compile(r"\b(?:Root|Up\.\w+)\.")


def short(word):
    """The last part of a name, with no opening bracket and no mark of a code or a category."""
    word = re.split(r"(?<=\w)[.-](?=[\w«])", word)[-1].strip("«»")
    word = re.sub(r"^([A-Z]\w*[a-z])ᶜ$", r"\1", word)
    word = word.rstrip("⟨⟬[").removesuffix("ᵖ") or word
    return word[0] if word in ("⊆ₗ", "⊂ₗ") else word


@cache
def signs():
    """The operators that stand for each of Lean's names."""
    found = defaultdict(set, {"Prod": {"×"}, "Nat": {"ℕ"}, "Int": {"ℤ"}, "Not": {"¬"}})
    for _, name, _, _, term, *_ in rows(ROOT / "names/notation.tsv"):
        head = term.lstrip("@").split()[0]
        # The categories that share one of Lean's instances are not spellings of each other.
        if not (name.endswith("ᶜ") and head.endswith((".category", ".instCategory"))):
            found[head].add(short(name.strip("◌").split("◌")[0]))
    return found


def spelled(word):
    """The ways in which a statement can write a word, each by its last part."""
    _, by_lean, by_name = table()
    leans = {word, by_name.get(word.replace(".", "-"), "-")[0]}
    leans |= {n for n, of in signs().items() if short(word) in {*of, short(n)}}
    both = {lean for lean, _ in defaults().values()}
    leans |= {lean for (_, x), (lean, _) in defaults().items() if x == word}
    found = {
        short(r[1])
        for lean in leans
        if lean
        for r in by_lean.get(lean, [])[: 1 + (lean in both)]
    }
    if word not in by_lean:
        found.add(short(word))
    return found.union(*(signs().get(lean, ()) for lean in leans))


def outside(text):
    """The words that stand outside all round brackets."""
    while "(" in text and text != (text := re.sub(r"\([^()]*\)", "", text)):
        pass
    return text.split()


@cache
def shapes():
    """The words of each operator, in order."""
    names = [n for n in {*table()[2], *prelude()} if "◌" in n]
    return {tuple(filter(None, n.split("◌"))) for n in names} | {("→",), ("×",)}


def unfolded(word):
    """The head of the body of an abbreviation, a name or its one operator; else the word itself."""
    _, by_lean, by_name = table()
    row = (by_lean.get(word) or [by_name.get(word.replace(".", "-"))])[0]
    d = row and declaration(*row[2:])
    if d and "abbrev" in d[2]:
        lines = place(row[2])[0].read_text("utf-8").split("\n")[d[3] - 1 + len(d[5]) :]
        left, _, body = " ".join(takewhile(str.strip, lines[:9])).partition(" = ")
        parts = set().union(*shapes())
        if ops := tuple(w for w in outside(body) if w in parts):
            return ops[0] if ops in shapes() else word
        if body.lstrip().startswith("("):
            return word
        bound = {word, *left.split()} | KEYWORDS
        for head in WORD.findall(body):
            if head not in bound and (head in by_name or not VARIABLE.fullmatch(head)):
                below = unfolded(head) if spelled(head) == spelled(word) else head
                return word if spelled(below) == spelled(word) else below
    return word


def instances(cls, asked):
    """Rows of names/instances.tsv: the name in its module, the type that it gives, a remark."""
    found, here = [], {r[2:]: r[1] for r in table()[0]}
    holds = defaultdict(list)
    for name, (_, direct, far) in sets().items():
        for m in direct:
            holds[m].append(name)
            holds[far.get(m)].append(name)
            if far.get(m, ("",))[0].startswith("mathlib.Underlying."):
                holds["late", m].append(name)
    asked = [w for w in asked if w != "_"]
    words, classes, named = [spelled(w) for w in asked], spelled(cls), set()
    classes |= {"SmallCategory", "LargeCategory"} if cls == "Category" else set()
    for module, there, gives, remark, *_ in rows(ROOT / "names/instances.tsv"):
        head, *rest = map(short, WORD.findall(gives))
        if cls != "_" and head not in classes:
            continue
        name = here.get((module, there), there).replace(".", "-")
        lacks = [not w & {*rest, *name.split("-")[:-1]} for w in words]
        free = sum(
            w not in table()[2] and bool(VARIABLE.fullmatch(w))
            for w in outside(gives)[1:]
        )
        if sum(lacks) <= free * (cls != "_"):
            named |= {w for w, no in zip(asked, lacks, strict=True) if not no}
            held = holds[module, there] + holds["late", name]
            held = held or holds[name] * (name != there)
            # Among those that lack a word, the ones that have the last words come first.
            order = sum(lacks), lacks[::-1], not held, len(gives)
            note = "; ".join(filter(None, (remark, holders(held))))
            found.append((*order, module, there, gives, note))
    found.sort()
    if not found or found[0][0]:
        if (below := [w if w in named else unfolded(w) for w in asked]) != asked:
            print(f"-- none; {' '.join(asked)} unfolds to {' '.join(below)}")
            return instances(cls, below)
        more = " These have a variable in place of one:" * bool(found)
        print("-- no instance has every word." + more)
    else:
        found = [f for f in found if not f[0]]
    for *_, module, there, gives, note in found[:60]:
        print(f"{here.get((module, there), there)} : {gives}")
        print(f"    from {module} use {there}" + f"    -- {note}" * bool(note))
    if len(found) > 60:
        print(f"and {len(found) - 60} more; name a type to narrow")


def elsewhere(types, chosen):
    """The types most of whose instances the chosen sets lack, each with a set that has them."""
    inner = set().union(*map(inside, chosen))
    holds, count = defaultdict(set), defaultdict(lambda: defaultdict(int))
    for name, (_, direct, far) in sets().items():
        for m in direct:
            holds[far.get(m)].add(name)
    for module, there, gives, *_ in rows(ROOT / "names/instances.tsv"):
        if held := holds.get((module, there)):
            for t in types & {*map(short, WORD.findall(gives)[1:3])}:
                count[t]["here"] += bool(held & inner)
                for s in sets():
                    count[t][s] += whole(s) and bool(held & inside(s))
    for t, n in count.items():
        most = max(n[s] for s in sets())
        if 5 * n["here"] < most:
            best = min(
                (s for s in sets() if 2 * n[s] >= most), key=lambda s: len(inside(s))
            )
            yield f"{t} (its instances are in {best})"


def codes(types, chosen):
    """The coded instances of the given types (paths, not classes) that the chosen sets lack."""
    inner = set().union(*map(inside, chosen))
    table_ = list(rows(ROOT / "names/instances.tsv"))
    classes = {r[2].split()[0] for r in table_}
    for module, there, gives, *_ in table_:
        if (
            there == "coded"
            and module in types
            and module.rpartition(".")[2] not in classes
        ):
            name = names_here().get((module, there), there).replace(".", "-")
            if not any(name in sets()[s][1] for s in inner):
                yield module, there, name


def stating(job):
    """The declarations of a file whose statement, with its blocks, has each word."""
    file, words = job
    text, found = file.read_text("utf-8"), []
    if not all(any(s in text for s in w) for w in words):
        return found
    module = module_of(file)
    end = 0
    for named, name, marks, line, around, lines in declarations(file):
        if line < end or name in KEYWORDS:
            continue
        end = line + len(lines)
        if HELPER.search(name) or {"ruleset", "instances"} & {*marks}:
            continue
        says = HIDDEN.sub("", " ".join(" ".join(lines).split()[len(marks) + 1 :]))
        own = {*map(short, WORD.findall(says))}
        both = own | {short(w) for b in around for w in WORD.findall(" ".join(b))}
        if all(w & both for w in words):
            lacks = sum(not w & own for w in words)
            found.append((lacks, len(says), ".".join((*module, *named)), name, says))
    return found


def stated(asked):
    words, here = [spelled(w) for w in asked], {r[2:]: r[1] for r in table()[0]}
    jobs = [(file, words) for file in sources()]
    with Pool(min(8, len(os.sched_getaffinity(0)))) as pool:
        found = sorted(d for ds in pool.imap_unordered(stating, jobs, 50) for d in ds)
    for *_, module, name, says in found[:40]:
        print(here.get((module, name), name), says[:200] + "…" * (len(says) > 200))
        print(f"    from {module} use {name}")
    if len(found) > 40:
        print(f"and {len(found) - 40} more; add a word to narrow")
    if not found:
        print("-- none")


ALIKE = {"0": "𝟘", "1": "𝟙", "≥": "≤", ">": "<", "max": "⊔", "min": "⊓", "≢": "≡"}
ALIKE |= dict.fromkeys(["^ₙ", "^ℤ", "^ℝ"], "^") | {"∉": "∈", "≐": "≡", "⟺": "↔"}
ALIKE |= dict.fromkeys(["#", "#'", "ℤ#", "ℚ#", "ℝ#", "nat_cast"], "ℕ↑")
ALIKE |= {"𝟘ℝ": "𝟘", "𝟙ℝ": "𝟙", "*ₘ": "*", "∑": "∑∈", "∏": "∏∈", "-#": "-"}
PLAIN = set("→×≡↔¬∃∀λ:=_，（）⇑⇓↥⊥⟩⟭⟧") | {"∨₁", "El", "Unit", "Type", "ℕ", "ℕ#", "Ω"}
# Lemmas on these are often stated for a more general form.
WIDER = {"∑'": "tsum_along SummationFilter", "∏'": "tprod_along SummationFilter"}
WIDER |= {"∫⁻": "∫⁻∂ volume", "∫∈": "∫∈∂ volume", "∫": "∫∂ interval_integral volume"}
ARITHMETIC = set("+-*/^𝟘𝟙∣•2") | {"⁻¹", "ℕ↑"}
CARRIERS = set("ℂℤℚ⧸") | {"ℝ≥0", "ℝ≥0∞", "EReal", "[X]", "Matrix", "MvPolynomial"}
CARRIERS |= {"EuclideanSpace", "Lp", "→ₗ", "→L", "→₀", "ZMod", "PowerSeries"}
# Their left side computes to the right, at any type or at ℕ and ℤ, so simp would go on forever.
LOOPS = {"smul-eq-mul", "nsmul-eq-mul", "add-vadd-zero", "Nat.cast-id", "Int.cast-id"}
LOOPS_ON_INTEGERS = {"zsmul-eq-mul", "ring_nsmul"}


def parts(text):
    """The binders of a statement as (bracket, names, type), the side that simp looks for, and the other."""
    binders, depth, start, top = [], 0, 0, []
    for m in re.finditer(r"[({⦃]|[)}⦄]|[^\s(){}⦃⦄]+", text):
        w = m[0]
        if w in "({⦃":
            start = m.start() if not depth else start
            depth += 1
        elif w in ")}⦄":
            depth -= 1
            if not depth:
                names, colon, type_ = text[start + 1 : m.start()].partition(" : ")
                if colon and not re.search(r"[(){}⦃⦄λ→]", names):
                    binders.append((text[start], names.split(), type_))
                else:
                    top.append(text[start : m.end()])
        elif not depth:
            top.append(w)
    stop = top.index("λ") if "λ" in top else len(top)
    arrows = [n for n, w in enumerate(top[:stop]) if w in ("→", ":")]
    top = top[arrows[-1] + 1 :] if arrows else top
    stop -= arrows[-1] + 1 if arrows else 0
    for sign in ("↔", "≡"):
        if sign in top[:stop]:
            n = top.index(sign)
            return binders, " ".join(top[:n]), " ".join(top[n + 1 :])
    return binders, " ".join(top), ""


def constants(text, bound, name):
    """The names and operators in a text, each in one spelling."""
    found = set()
    inner = re.findall(r"λ([^.:]*)|[({⦃]([^(){}⦃⦄:=λ]+?) : ", text)
    bound = bound | set(" ".join(a + b for a, b in inner).replace("(", " ").split())
    text = re.sub(r"[{⦃][^\s{}⦃⦄]+ = ", "(", text)
    for w in WORD.findall(text):
        head, *rest = w.rstrip(".").split(".")
        if head in bound or not head:
            found |= {"." + r for r in rest if not r.isdigit()}
        elif "◌" in w:
            found |= {short(p) for p in w.split("◌") if p}
        else:
            # `I.re` is a field of a constant.
            whole = name(w.rstrip("."))
            if rest and whole == rest[-1] and name(head) != head:
                found |= {name(".".join([head, *rest[:-1]])), "." + whole}
            else:
                found.add(whole)
    return {ALIKE.get(w, w) for w in found} - PLAIN


@cache
def names_here():
    """The name here of each (module, name there)."""
    here = {r[2:]: r[1] for r in table()[0]}
    return here | {(v[2], k): here.get(v[:2], k) for k, v in prelude().items()}


@cache
def gathered():
    """The lemmas that the sets under Rules name by their paths."""
    texts = [f.read_text("utf-8") for f in (ROOT / "src/Rules").glob("*Simps.antt")]
    return set(re.findall(r"(?<=[( ])mathlib\.[^\s,()]+(?=[,)])", " ".join(texts)))


def simp_lemmas(file):
    """The members of a file's sets for simp: words on the left, classes asked, words on the right, path, size of the left side, whether it is a law for any type."""
    here = names_here()
    text, found = file.read_text("utf-8"), []
    sets = re.findall(r"^pub ruleset \S*(?:simps|entries) =\s*\(([^)]*)\)", text, re.M)
    members = {w for s in sets for w in WORD.findall(s)}
    module = ".".join(
        ("mathlib", *file.relative_to(ROOT / "src").with_suffix("").parts)
    )
    members |= {w[len(module) + 1 :] for w in gathered() if w.startswith(module + ".")}
    if not members:
        return found
    far = {b[3]: b[1:3] for b in brought(text)}
    path = []
    for m in re.finditer(
        r"^( *)(?:pub )?mod (\S+) where$|^( +)(?:unfoldable )?pub from (\S+) use((?:.|\n {6})*)",
        text,
        re.M,
    ):
        path = [*path[: len(m[1] or m[3] or "") // 2], *filter(None, [m[2]])]
        for leaf in (m[5] or "").split(","):
            if ws := leaf.split():
                far[".".join([*path, ws[-1].strip("«»")])] = (m[4], ws[0])
    decls = list(declarations(file))
    own = {".".join([*d[0], d[1]]) for d in decls}
    for named, lemma, marks, _, around, lines in decls:
        if ".".join([*named, lemma]) not in members or lemma.endswith("ᵖ"):
            continue

        def name(w, named=named):
            w = HIDDEN.sub("", w)
            for n in range(len(named), -1, -1):
                if (q := ".".join([*named[:n], w])) in own:
                    block, _, last = q.rpartition(".")
                    at = (f"{module}.{block}".rstrip("."), last)
                    return short(q) if at not in here else here[at]
            return here.get(far.get(w)) or short(w)

        blocks = [" ".join(b) for b in around]
        says = " ".join(" ".join(lines).split()[len(marks) + 1 :])
        binders, left, right = parts(says)
        binders += [b for t in blocks for b in parts(t)[0]]
        bound = {n for b in binders for n in b[1]}
        for t in [*blocks, says]:
            bound |= set(
                " ".join(re.findall(r"{([^{}:=]*)}", t)).replace(",", " ").split()
            )
        needs, seen = constants(left, bound, name), set(re.split(r"[\s(){}⦃⦄.]+", left))
        if not needs - {"𝟘", "𝟙"}:
            continue
        size = len(WORD.findall(left))
        for bracket, names, type_ in reversed(binders):
            if bracket != "⦃" and seen & {*names}:
                needs |= constants(type_, bound, name)
                seen |= set(re.split(r"[\s(){}⦃⦄.]+", type_))
        wanted = {
            b[2].split()[0] for b in binders if b[0] == "⦃" and seen & {*b[2].split()}
        }
        path_ = ".".join([module, *named, lemma])
        # A law of arithmetic for any type is looked up at each type that the goal shows.
        generic = needs <= ARITHMETIC and bool(wanted) and " ↔ " not in says
        found.append(
            (needs, wanted, constants(right, bound, name), path_, size, generic)
        )
    return found


def all_simp_lemmas():
    """simp_lemmas of every file, cached in the user's cache folder until a file that they come from changes."""
    files = sorted((ROOT / "src").rglob("*.antt"))
    tables = [*sorted(ROOT.glob("names/*")), *sorted(roots()["std"].rglob("*.antt"))]
    marks = [(f, f.stat().st_mtime_ns) for f in [*files, *tables, Path(__file__)]]
    home = (
        Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
        / "mathlib-antt"
    )
    kept = home / f"simp-{hashlib.sha256(repr(marks).encode()).hexdigest()[:16]}.json"
    with suppress(OSError, ValueError):
        found = json.loads(kept.read_text("utf-8"))
        return [(*map(set, d[:3]), *d[3:]) for d in found]
    gathered()  # before the workers fork, so that they share it
    with Pool(min(8, len(os.sched_getaffinity(0)))) as pool:
        found = [d for ds in pool.imap_unordered(simp_lemmas, files, 50) for d in ds]
    with suppress(OSError):
        home.mkdir(parents=True, exist_ok=True)
        for old in sorted(home.glob("simp-*.json"), key=lambda f: f.stat().st_mtime)[
            :-3
        ]:
            old.unlink()
        part = kept.with_suffix(f".{os.getpid()}")
        part.write_text(json.dumps(found, default=sorted), "utf-8")
        part.replace(kept)
    return found


def lacking(words):
    """The classes of the hierarchy to which no instance leads from the classes and types among the words."""
    below, have = defaultdict(set), set(words)
    types = {short(w) for w in words}
    for module, there, gives, *_ in rows(ROOT / "names/instances.tsv"):
        head, *rest = WORD.findall(gives)
        name = names_here().get((module, there), there).replace(".", "-")
        if "-to_" in name and all(VARIABLE.fullmatch(w) for w in rest):
            below[name.split("-to_")[0]].add(head)
        elif {short(w) for w in rest} & types:
            have.add(head)
    todo = list(have)
    while todo:
        new = below[todo.pop()] - have
        have |= new
        todo += new
    return {*below, "Add"} - have


def simp_set(text):
    """Prints a ruleset of the lemmas whose left side has only the statement's words, or words that those lemmas bring in."""
    by_name, here = table()[2], names_here()

    def name(w):
        row = by_name.get(w.replace(".", "-"))
        return row[1] if row else short(w)

    bound = {
        w
        for w in WORD.findall(text)
        if w not in by_name and re.fullmatch("[a-zα-ω]", w)
    }
    for names in re.findall(r"[({⦃]([^(){}⦃⦄:=λ]+?) : ", text):
        bound |= set(names.split())
    words = constants(text, bound - {"π"}, name)
    for row in table()[0]:
        if row[2:] in defaults() and {row[1], row[3]} & words:
            term, block = defaults()[row[2:]][1], row[1].removesuffix(row[3])
            words |= constants(term, set(), lambda w, b=block: name(name(b + w)))
    words |= {w for sign in words & WIDER.keys() for w in WIDER[sign].split()}
    # The types that the names take and give count too: eval speaks of `R [X]`, and ℂ of ℝ.
    maps = set()
    for w in [*WORD.findall(text), *operators(["(", *WORD.findall(text), ")"])]:
        row = by_name.get(w.replace(".", "-"))
        if d := row and w not in bound and declaration(*origin(*row[2:])):
            says = " ".join([*map(" ".join, d[4]), *d[5]])
            says = re.sub(r"⦃[^⦃⦄]*⦄", "", says)
            types = [
                t for t in WORD.findall(says) if t in by_name or "◌" + t in by_name
            ]
            words |= {name(t) for t in types if not t[0].islower() and len(d[5]) < 9}
            maps |= {t for t in WORD.findall(says) if t[0] in "→≃"}
    words |= {"ℝ"} if "ℂ" in words else set()
    words |= {short(w) for w in words}
    lean = {r[1]: r[0] for r in table()[0] if r[1] in words}
    words |= {s for w in lean.values() for s in signs().get(w, ())}
    # `Equiv.symm e` tells that `e` is an `α ≃ β`.
    homes = {w.rpartition(".")[0] for w in lean.values() if short(w)[:1].islower()} - {
        ""
    }
    words |= homes | {s for w in homes for s in signs().get(w, ())}
    words |= {"≃"} if "Equiv" in homes else set()
    words |= {"Finset.univ"} if {"∑", "∏"} & set(text.split()) else set()
    words |= {"ℝ"} if "ℝ" in text else set()
    classes = lacking(words | maps | {"ℕ"} & set(WORD.findall(text)))
    every = [d for d in all_simp_lemmas() if not d[1] & classes]
    # `real_simps` has the laws for any type at ℝ, and `polynomial_simps` those of 𝟘 and 𝟙 at `R [X]`.
    given = set(re.findall(r"⦃\S+ : (\S+)", text))
    real = "ℝ" in words and not words & CARRIERS and "Add" in lacking(given)
    if real or "[X]" in words:
        every = [d for d in every if not d[5]]
    # One round more, with what the lemmas on the statement's own names leave.
    named = {w for w in words if w[0].isalpha() or w[0] == "."} - set("ℝℂℤℚ")
    more = words.union(*(d[2] for d in every if d[0] <= words and d[0] & named))
    more |= {"𝟘", "𝟙"} & set().union(
        *(d[2] for d in every if d[0] <= more and d[0] & named)
    )
    found = sorted(
        (not d[0] <= words, -len(d[0]) - d[4] / 99, d[3]) for d in every if d[0] <= more
    )
    loops = LOOPS | (LOOPS_ON_INTEGERS if "ℤ" in words else set())
    found = [d[2] for d in found if here.get(tuple(d[2].rsplit(".", 1))) not in loops]
    print("ruleset fitting = (" + ",\n    ".join(found[:400]) + ")")
