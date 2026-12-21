#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The catalog of the codes of antt's findings: the pages under docs/elaborator/codes/, made from the sources.

A finding is a variant of an enum that the macro `shaped!` declares (crates/antt-elab/src/matter.rs;
docs/elaborator/messages-as-data.md). Each has a code, a doc comment and typed fields. This reads those
declarations as text, so it needs no build, and writes a page for each enum of findings (five for the largest: SPLIT),
a page for each file's types of fields, which the same macro declares, and README.md, which lists the pages.

    python3 tools/codes-page/codes.py --write    make the pages anew
    python3 tools/codes-page/codes.py --check    fail if the pages are not what --write would make (devloop.sh)
    python3 tools/codes-page/codes.py --cases    this tool's own small tests
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "crates/antt-elab/src"
PAGES = ROOT / "docs/elaborator/codes"
# The kinds with the most findings get a page for each span of the code's first letter, so that no page passes 20,000 characters.
# They are named, and no count chooses them: two changes could pass a count together, merge cleanly, and leave the pages stale.
SPLIT = ("Scope", "TypeMismatch")
SPANS = [("a", "c"), ("d", "l"), ("m", "n"), ("o", "s"), ("t", "z")]

# `pub enum Finding in Kind {`, or `pub enum Finding of a tactic {`
HEAD = re.compile(r"^pub enum (\w+) (?:in (\w+)|of a tactic) \{$")
# `Variant = "its-code"`, then `of KernelsKind` or `in Kind, Class`, then `{`, `{ fields },` or `,`
VARIANT = re.compile(
    r'^    (\w+) = "([a-z0-9-]+)"(?: of (\w+)| in (\w+), (\w+))?\s*(.*)$'
)


# `pub enum Name {`, `pub struct Name {` or `pub struct Name(pub Type);`: a type of fields
TYPE = re.compile(r"^pub (?:(enum|struct) (\w+) \{|struct (\w+)\(pub (.+)\);)$")
# a call of the macro, at column 0
CALL = re.compile(r"^(?:\w+::)*shaped! ?[{(]")
# `Form`, then `{`, `{ fields },` or `,`
FORM = re.compile(r"^    (\w+)\s*(.*)$")
# `impl Datum for Name {` in matter.rs: what a field's type may name beside the types that `shaped!` declares
BASIC = re.compile(r"^impl(?:<T: Datum>)? Datum for (?:\w+::)*(\w+)(?:<T>)? \{$", re.M)


def split_fields(text):
    """`a: T, b: Vec<(U, V)>` at its commas outside brackets."""
    out, depth, part = [], 0, ""
    for c in text:
        depth += c in "<(["
        depth -= c in ">)]"
        if c == "," and depth == 0:
            out.append(part)
            part = ""
        else:
            part += c
    out.append(part)
    return [p.strip() for p in out if p.strip()]


FIELD = re.compile(r"^(\w+): (\S.*)$")


def field(text, about, where):
    """`name: Type` as (name, type, doc). It stops at anything else: a comment, or a type that goes on in the next line."""
    f = FIELD.match(text)
    balanced = f and all(
        f.group(2).count(a) == f.group(2).count(b) for a, b in ("<>", "()", "[]")
    )
    if not balanced or any(sign in text for sign in ("//", "/*", "{", "}")):
        raise SystemExit(
            f"codes.py: {where}: I cannot read this as a field, `name: Type` on one line: {text!r}"
        )
    return (f.group(1), f.group(2), about)


def fields_after(lines, i, rest, file, name):
    """The fields of the variant `name`, whose line is `lines[i]` and ends in `rest`; and the line at which the variant ends."""
    fields = []
    if rest.startswith("{") and rest.rstrip(",").endswith("}"):
        inside = rest.rstrip(",")[1:-1]
        fields = [field(f, "", f"{file}:{i + 1}") for f in split_fields(inside)]
    elif rest == "{":
        i, about = i + 1, []
        while i == len(lines) or lines[i].strip() not in ("},", "}"):
            if i + 1 >= len(lines):
                raise SystemExit(
                    f"codes.py: {file}: the file ends among the fields of {name}"
                )
            f = lines[i].strip()
            if f.startswith("///") and not f.startswith("////"):
                about.append(f[3:].strip())
            # (an attribute alone on its line; one with a field after it goes on to `field`, which stops at it)
            elif (f.startswith("#[") and f.endswith("]")) or f.startswith("//"):
                pass
            else:
                # (a doc comment is of the field that follows it, and of no other in that line)
                for one in split_fields(f):
                    fields.append(
                        field(
                            one.removeprefix("pub "), " ".join(about), f"{file}:{i + 1}"
                        )
                    )
                    about = []
            i += 1
    elif rest not in (",", ""):
        raise SystemExit(
            f"codes.py: {file}:{i + 1}: I cannot read the end of this line: nothing may follow the variant's comma or brace: {lines[i]!r}"
        )
    return fields, i


def findings(text, file="(text)"):
    """The enums of findings that `text` declares: (enum's name, kind or None, its doc, variants); a variant is
    (code, name, kind, class, doc, fields), a field (name, type, doc). A variant's kind is the error's kind for a tactic's
    finding, the kernel's own kind in the home `KernelRejected`, and else None: the enum's kind holds."""
    enums, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        head = HEAD.match(lines[i])
        if not head:
            if re.search(r"\benum \w+ (in \w+|of a tactic)\b", lines[i]) and not lines[
                i
            ].lstrip().startswith("//"):
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: this looks like the head of an enum of findings, and I cannot read it. A head is "
                    f"`pub enum Name in Kind {{` or `pub enum Name of a tactic {{`, alone on its line, at column 0: {lines[i]!r}"
                )
            i += 1
            continue
        doc, _ = docs_over(lines, i)
        variants, said, i = [], [], i + 1
        while i < len(lines) and lines[i] != "}":
            line = lines[i]
            # (a doc comment however far it is indented: rustfmt does not reach into the macro's call)
            if line.strip().startswith("///") and not line.strip().startswith("////"):
                said.append(line.strip()[3:].strip())
                i += 1
                continue
            # (a plain comment or an empty line between variants is skipped)
            if not line.strip() or line.strip().startswith("//"):
                i += 1
                continue
            v = VARIANT.match(line)
            if not v:
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: I cannot read this line of an enum of findings. A variant is four spaces and "
                    f'Name = "its-code", then one of: {{ fields }}, {{ at the end of the line, or a comma. Nothing may follow it: {line!r}'
                )
            name, code, kernels, kind, klass, rest = v.groups()
            if not "".join(said):
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: I find no doc comment over this variant, and its row is made of one: {line!r}"
                )
            fields, i = fields_after(lines, i, rest, file, name)
            variants.append(
                (code, name, kind or kernels, klass, " ".join(said), fields)
            )
            said, i = [], i + 1
        enums.append((head.group(1), head.group(2), doc, variants))
    return enums


def docs_over(lines, i):
    """The doc comment that stands over `lines[i]`, and the line before it."""
    j, doc = i - 1, []
    while j >= 0 and lines[j].startswith("///"):
        doc.insert(0, lines[j][3:].strip())
        j -= 1
    return " ".join(doc), (lines[j] if j >= 0 else "")


def hyphened(name):
    """`DoNotUnfold` as `do-not-unfold`: as `hyphened` in crates/antt-elab/src/report.rs, which writes a form's name so. (ASCII's capitals alone, as there.)"""
    return re.sub(
        r"[A-Z]", lambda c: c.group().lower(), re.sub(r"(?<!^)([A-Z])", r"-\1", name)
    )


def types(text, file="(text)"):
    """The types of fields that `text` declares by `shaped!`: (name, its doc, what it is). What it is: ("enum", forms), a form being
    (its name in the report, the variant's name, doc, fields); ("struct", fields); or ("newtype", the type that it holds)."""
    out, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        if not CALL.match(lines[i]):
            i += 1
            continue
        i += 1
        while i < len(lines) and lines[i].startswith("///"):
            i += 1
        head = TYPE.match(lines[i]) if i < len(lines) else None
        doc, _ = docs_over(lines, i)
        if i < len(lines) and HEAD.match(lines[i]) and doc:
            continue
        if not head or not doc:
            raise SystemExit(
                f"codes.py: {file}:{i + 1}: I cannot read what this call of `shaped!` declares. After the line `shaped! {{` come a doc comment at column 0 and then, "
                f"alone on its line, `pub enum Name {{`, `pub struct Name {{`, `pub struct Name(pub Type);` or the head of an enum of findings: {(lines[i] if i < len(lines) else '')!r}"
            )
        sort, name, newtype, holds = head.groups()
        if newtype:
            out.append((newtype, doc, ("newtype", holds)))
        elif sort == "struct":
            fields, i = fields_after(lines, i, "{", file, name)
            out.append((name, doc, ("struct", fields)))
        else:
            forms, said, i = [], [], i + 1
            while i < len(lines) and lines[i] != "}":
                line = lines[i]
                if line.strip().startswith("///") and not line.strip().startswith(
                    "////"
                ):
                    said.append(line.strip()[3:].strip())
                elif line.strip() and not line.strip().startswith("//"):
                    form = FORM.match(line)
                    if not form or not "".join(said):
                        raise SystemExit(
                            f"codes.py: {file}:{i + 1}: I cannot read this line of the enum {name}. A form is a doc comment, then four spaces and "
                            f"its name, then one of: {{ fields }}, {{ at the end of the line, or a comma. Nothing may follow it: {line!r}"
                        )
                    fields, i = fields_after(
                        lines, i, form.group(2), file, form.group(1)
                    )
                    forms.append(
                        (hyphened(form.group(1)), form.group(1), " ".join(said), fields)
                    )
                    said = []
                i += 1
            out.append((name, doc, ("enum", forms)))
        i += 1
    return out


def not_told_of(type_text, known):
    """The first name in a field's type that is not among `known`, if there is one. (A path counts by its last name.)"""
    return next(
        (
            n
            for n in re.findall(r"[A-Za-z_]\w*", re.sub(r"\w+::", "", type_text))
            if n not in known
        ),
        None,
    )


def prose(text):
    """A doc comment as a paragraph: rustdoc's link brackets go."""
    return re.sub(r"\[(`[^`]*`)\]", r"\1", text)


def cell(text):
    """A doc comment as a cell of a table: as a paragraph, with each bar escaped."""
    return prose(text).replace("|", "\\|")


def named(where):
    """What a file's pages are named after: the file, or the folder of a tactic whose findings stand in its `told.rs`."""
    path = Path(where)
    return (path.parent.name if path.name == "told.rs" else path.stem).replace("_", "-")


def pages():
    """The pages, by their file names."""
    files = (
        [SRC / "matter.rs"]
        + sorted((SRC / "matter").glob("*.rs"))
        + sorted((SRC / "elab/forms").rglob("*.rs"))
    )
    # (No count stands on a page, for the reason at SPLIT.)
    homes, tactics, of_fields = [], [], []
    for path in files:
        if path.name == "tests.rs":
            continue
        where = path.relative_to(ROOT / "crates/antt-elab").as_posix()
        text = path.read_text(encoding="utf-8")
        for name, kind, doc, variants in findings(text, "crates/antt-elab/" + where):
            (homes if kind else tactics).append((kind, where, name, doc, variants))
        declared = types(text, "crates/antt-elab/" + where)
        if declared:
            of_fields.append((where, declared))
    made = "*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*"

    basic = sorted(set(BASIC.findall((SRC / "matter.rs").read_text(encoding="utf-8"))))
    known = set(basic) | {name for _, declared in of_fields for name, _, _ in declared}

    def all_told_of(type_texts, of, where):
        """It stops at a type that names what no page would tell of."""
        for t in type_texts:
            named = not_told_of(t, known)
            if named:
                raise SystemExit(
                    f"codes.py: crates/antt-elab/{where}: `{t}`, in {of}, names `{named}`, and I find no declaration of it. Declare it by `shaped!` in matter.rs, "
                    "matter/ or elab/forms/; or, if it is a basic datum, add `impl Datum for` it to matter.rs"
                )

    def held(fields, of, where):
        """The cell of a variant's fields."""
        all_told_of((t for _, t, _ in fields), of, where)
        return "; ".join(f"`{n}: {cell(t)}`" for n, t, _ in fields) or "none"

    def of_the_fields(fields):
        return "".join(
            f" `{n}`: {cell(d)}" + ("" if d.endswith((".", ".)")) else ".")
            for n, _, d in fields
            if d
        )

    def table(variants, of_a_tactic, where):
        head = (
            "| Code | Variant | "
            + ("Kind, class | " if of_a_tactic else "")
            + "What was found | Fields |"
        )
        rows = [head, "|---|---|" + ("---|" if of_a_tactic else "") + "---|---|"]
        for code, name, kind, klass, doc, fields in sorted(variants):
            mid = f"`{kind}`, `{klass}` | " if of_a_tactic else ""
            kernels = (
                "the kind that it holds"
                if kind == "ItsOwn"
                else f"the kernel's `{kind}`"
            )
            said = cell(doc) + (f" ({kernels})" if kind and not of_a_tactic else "")
            rows.append(
                f"| `{code}` | `{name}` | {mid}{said}{of_the_fields(fields)} | {held(fields, name, where)} |"
            )
        return rows

    out, by_kind, of_tactics = {}, [], []

    def put(page, where, text):
        if page in out:
            raise SystemExit(
                f"codes.py: crates/antt-elab/{where}: what it declares would be written over another file's page, {page}. A page of findings is named after their kind, "
                "or after the tactic's file; a page of types after the file: so one enum of findings for each kind, and no two files of one name"
            )
        out[page] = text

    for kind, where, name, doc, variants in sorted(homes):
        # (by the first letter of the code, so that a new row moves no other row to another page)
        spans = SPANS if kind in SPLIT else [("a", "z")]
        for first, last in spans:
            rows = [
                v
                for v in variants
                if first <= v[0][0] <= last or (first == "a" and v[0][0] < "a")
            ]
            if not rows:
