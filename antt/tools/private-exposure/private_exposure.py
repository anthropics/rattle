#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Private names in public signatures — an audit of antt's hand-written surface sources (lib/src, port/seplogic/src,
port/collections/src; port/cubical/src is generated).

A declaration that is not marked `pub` is private: it cannot be named outside its module and the modules below it. But
nothing stops a PUBLIC declaration's
signature from mentioning one: the exported type then prints the private name module-qualified, unwritable by a
user (port/seplogic/README.md "How Lean is rendered", the Names bullet's sentence on file-private aliases), and when
the private name is an alias for an application of a shared definition (`P ∗ Q = Bi.sep ◌·◌ 𝓟 P Q`) or a law record
passed by hand (`𝓤 : IsUra M M-op ε`), a type that carries it makes the checker compare under the alias and then unfold
it.  This tool lists that exposure so it can be weighed; it changes
nothing and, unless --strict, never fails on what it finds.

For each .antt file under the given roots it finds the private names of the file (signatures without `pub`; a
`data` without it together with its constructors; a `record` without it together with its fields; a field without it of any
record) and every `pub` declaration of the
same file whose SIGNATURE mentions one — the `name : …` line and its more-indented continuation lines up to the
defining clause, never the body; also the telescopes of `mod _ (…)` section headers (which prefix every declaration in
the section: a header counts as public if some declaration of its section is) and of public `data`/`record` headers.  A binding occurrence `(x : A)` in a
signature is itself not a use (later uses of that x in the same signature still count), and a later section whose header
re-binds a private's spelling as a parameter shadows it for the section.  Uses that precede the private declaration are not counted (scope runs forward; such a
use names an earlier section's parameter of the same spelling).  Declarations inside `where` blocks are local and
skipped on both sides.  The other marks (`unfoldable`, `abbrev`) are read past.  Each mention is classified, positionally:
  applied  the private name heads an application (`Fr' p R P Q`) or is the operator of an infix/mixfix use (`P ∗ Q`);
  passed   it is an argument of something else (`le ◌·ᵒ◌ x y`, `IsUra M M-op M-one`), is projected from
           (`𝔅.base`), or is an operator's underscore form used as a value;
  alone    it stands by itself as a type or an index (`SProp`, `… → M`).
("Applied" is decided from the neighboring tokens — after an opener or one of the file's operator parts, and
followed by an operand — so it is a guess where an unknown operator is involved.)  A private name is "typed by a law
record" when its own type's result, after the last top-level arrow, is headed by Is… (other than the h-level
predicates IsProp / IsSet / IsContr / IsOfHLevel), …Laws, BiBase, BiClass, BiUpdate or Fintype: the instances the README's rendering notes
are about.  Line-based and heuristic (antt has no reusable parser for this): good for ranking and for watching the
trend, not a proof of absence.

usage: private_exposure.py ROOT… [--all] [--top N] [--tsv FILE] [--strict] [--quiet]
       private_exposure.py --self-test
  (default)   one row per module with a law-record-typed private name in a public signature, then the total
  --all       one row per module with any exposure
  --top N     also print the N private names mentioned by the most public signatures
  --tsv FILE  write one row per exposed private name
  --strict    exit 1 if any law-record-typed private name is exposed (default: exit 0 whatever is found)
  --quiet     print the total line only (no table, no --top list)
"""

import collections
import itertools
import os
import re
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION
except ImportError:  # run by its path
    from antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION

MARKS = "(" + ANY_MARKS + ")"  # what may stand in front of a declaration, `pub` last
DECL_RE = re.compile(
    r"^(\s*)"
    + MARKS
    + r"([^\s(){}:=]+(?:\s+[^\s(){}:=]+)*)(\s+\{[^}]*\})?\s*:(?:\s+(.*?))?\s*$"
)  # `a b : T` declares both
DATA_RE = re.compile(r"^(\s*)" + MARKS + r"(data|record)\s+([^\s(){}:=]+)")


def unmarked(marks):
    """Is `pub` missing among the marks that a declaration's line begins with?"""
    return "pub" not in marks.split()


RECORD_HEAD_RE = re.compile(r"^Is[A-Z]|Laws$|^BiBase$|^BiClass$|^BiUpdate$|^Fintype$")
HLEVEL_HEADS = {
    "IsProp",
    "IsSet",
    "IsContr",
    "IsOfHLevel",
}  # the prelude's h-level predicates match Is… but are not law records
OPENERS = {"(", "{", "[", "→", ":", ",", "×", "⊎", "≡", ".", "↔"}
CLOSERS = {")", "}", "]", "[", "→", ",", ":", "×", "⊎", "≡", "↔"}


def tokens(s):
    """A dotted word is its first name and the rest: '𝔅.base.sep' is '𝔅' and '.base.sep'."""
    return re.findall(
        r"[(){}\[\],]|[^\s(){}\[\],.]+(?=\.[^\s(){}\[\],.])|[^\s(){}\[\],]+", s
    )


def name_parts(name):
    """The tokens under which a (possibly mixfix) name appears when USED: '◌·ᵃ◌' -> ['·ᵃ'], '⟦◌⸴◌⟧◌' -> ['⟦', '⸴', '⟧']."""
    if "◌" in name:
        parts = [p for p in name.split("◌") if p]
        return parts or [name]
    return [name]


def uncomment(s):
    return LINE_COMMENT.sub(
        "", s
    ).rstrip()  # {- -} blocks and quoted texts are not handled


def op_shape(name):
    """'infix' (an operand precedes the first part: ◌+◌, ◌⁻¹), 'prefix' (nothing does: ⊖◌, ⟨upd⟩◌) or 'closed' (｛◌｝: parts at both ends, so no neighbor is checked)."""
    if name.startswith("◌"):
        return "infix"
    return "prefix" if name.endswith("◌") else "closed"


def collect_ops(text, ops):
    """Operator names on a line: the operators in play in the file."""
    for op in re.findall(r"[^\s(){}\[\],:]*◌[^\s(){}\[\],:]*", text):
        if op.strip("◌"):
            ops.add(op)


def parse_file(path):
    """Declarations and operator names of one file.

    Returns (decls, ops).  decls: (name, is_private, signature_text, line_no, kind, indent) for every non-local
    declaration — kind 'decl' for a signature, 'data'/'record' for a type declaration's header (its telescope as the
    signature), 'member' for a constructor (private when its data type is) or a field (private when its record is, or
    when it is not itself marked `pub`), 'module' for a section
    header's telescope (name '_'; private when every declaration of the section is).  ops: every operator name that
    appears outside where blocks, from which operator parts and their roles are derived.
    """
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    decls, ops = [], set()
    where_stack = []  # indents of open 'where' lines; anything indented past the top is a local item
    member_of = None  # (indent, is_private, 'data' or 'record') while inside a data/record declaration's block
    i = 0
    while i < len(lines):
        line = lines[i]
        text = uncomment(line)
        stripped = text.strip()
        if not stripped:
            i += 1
            continue
        indent = len(line) - len(line.lstrip())
        while where_stack and indent < where_stack[-1]:
            where_stack.pop()
        if member_of and indent <= member_of[0]:
            member_of = None
        if stripped == "where":
            where_stack.append(indent)
            i += 1
            continue
        if where_stack and indent > where_stack[-1]:
            i += 1
            continue
        if re.match(
            r"((unfoldable|abbrev)\s+)*mutual\s*$", stripped
        ):  # (`pub` stands on each member, never on the block)
            i += 1
            continue
        collect_ops(stripped, ops)
        if re.match(
            r"infix[lr]?\s+\d", stripped
        ):  # a fixity line (its names were collected above)
            i += 1
            continue
        if head := re.match(
            SECTION, stripped
        ):  # a section header: its telescope, up to 'where', is a signature
            tele, j = stripped, i
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(lines):
                nxt = uncomment(lines[j + 1]).strip()
                j += 1
                if not nxt:
                    continue  # a comment-only or blank line inside the telescope
                if DECL_RE.match(nxt) or DATA_RE.match(nxt):
                    raise SystemExit(
                        f"private_exposure.py: {path}:{i + 1}: a '{head[0]}' header with no 'where' before the next declaration"
                    )
                collect_ops(nxt, ops)
                tele += " " + nxt
            tele = re.sub(r"\bwhere\s*$", "", tele[head.end() :].lstrip())
            decls.append(
                ("_", True, tele, i + 1, "module", indent)
            )  # (whether it is private is settled at the end)
            i = j + 1
            continue
        m = DATA_RE.match(text)
        if m:
            tele, j = text[m.end() :], i
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(
                lines
            ):  # the header may run over several lines, 'where' last
                nxt = uncomment(lines[j + 1]).strip()
                if nxt and (
                    len(lines[j + 1]) - len(lines[j + 1].lstrip()) <= indent
                    or (DECL_RE.match(nxt) and nxt != "where")
                ):
                    break  # no 'where': an abstract header (or a layout this tool does not know)
                j += 1
                if nxt:
                    collect_ops(nxt, ops)
                    tele += " " + nxt
            tele = re.sub(r"\bwhere\s*$", "", tele)
            decls.append(
                (m.group(4), unmarked(m.group(2)), tele, i + 1, m.group(3), indent)
            )
            member_of = (indent, unmarked(m.group(2)), m.group(3))
            i = j + 1
            continue
        m = DECL_RE.match(text)
        if m and not (set(m.group(3).split()) & RESERVED):
            names, private, sig = (
                m.group(3).split(),
                unmarked(m.group(2)),
                (m.group(5) or ""),
            )
            name = names[0]
            kind = "decl"
            if member_of and indent > member_of[0]:
                kind, private = (
                    "member",
                    member_of[1] or (member_of[2] == "record" and private),
                )
            first_part = name_parts(name)[0]
            j = i + 1
            while j < len(lines):  # continuation lines of the signature
                nxt = lines[j]
                if not nxt.strip():
                    break
                if len(nxt) - len(nxt.lstrip()) <= indent:
                    break
                ns = uncomment(nxt).strip()
                if not ns:
                    j += 1
                    continue
                if DECL_RE.match(ns) or DATA_RE.match(ns):
                    break
                head = ns.split()[0]
                if "=" in ns and (
                    head == name or head == first_part or ns.startswith(name)
                ):
                    break  # the defining clause
                collect_ops(ns, ops)
                sig += " " + ns
                j += 1
            for name in names:
                decls.append((name, private, sig, i + 1, kind, indent))
            i = j
            continue
        if re.search(
            r"\bwhere\s*$", stripped
        ):  # a clause ending in `where`: its block's members (indented past it) are local
            where_stack.append(indent + 1)
        i += 1
    for n in range(
        len(decls) - 1, -1, -1
    ):  # (from the last, so that a section inside a section is settled first)
        name, _, sig, line_no, kind, indent = decls[n]
        if kind == "module":
            inside = itertools.takewhile(
                lambda d, indent=indent: d[5] > indent, decls[n + 1 :]
            )
            decls[n] = (name, all(d[1] for d in inside), sig, line_no, kind, indent)
    return decls, ops


class Ops:
    """Operator parts of a file: which tokens are parts, which close an operator (so an operand ends there), and the
    families of names sharing a first part (｛◌｝ / ｛◌،◌｝), so a use is credited to the name whose parts it spells."""

    def __init__(self, names):
        self.parts, self.closing, self.families = (
            set(),
            set(),
            collections.defaultdict(list),
        )
        for n in names:
            ps = name_parts(n)
            self.parts.update(ps)
            if not n.endswith("◌"):
                self.closing.add(
                    ps[-1]
                )  # last part of a postfix or closed operator: an operand ends with it
            self.families[ps[0]].append((n, ps))
        self.starts = {
            ps[0]
            for f in self.families.values()
            for n, ps in f
            if not n.startswith("◌")
        }  # first parts of prefix/closed operators: an operand may start with one

    def operand(self, tok):
        """Can an operand END with this token?"""
        if tok is None or tok in OPENERS or tok.endswith("."):
            return False
        return tok not in self.parts or tok in self.closing

    def opener(self, tok):
        """Does a new operand START after this token?"""
        return (
            tok is None
            or tok in OPENERS
            or tok.endswith(".")
            or (tok in self.parts and tok not in self.closing)
        )


