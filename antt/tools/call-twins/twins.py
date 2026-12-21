#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""twins.py OUT DIR...
twins.py --cases

Twins, made by program, of right antt texts that have a recursive call in a one-line clause (fixtures/calls/README.md).
A twin says what its source says, so antt should judge it as it judges the source. What it changes is WHEN antt learns something:
a blank of a recursive call has its value at the call, so the fixtures as written do not open one.

  U   'let zz00 : ZZ0 = unfold zzdd in zz0c in' at the head of every clause that has a recursive call. (Nothing is carried anywhere:
      docs/elaborator/matches/ §11.2, §11.8. The twin stays as one more text that says what its source says.)
  S   U, and ONE argument ARG of ONE recursive call becomes '(zzidw zzm ARG)'. That IS ARG, but it does not compute until the blank zzm
      is decided, by text that stands after the right-hand side.
  B   U, and ONE argument becomes a blank by itself, bound by 'let zzb : T = _ in' and decided after the right-hand side by
      'zzsame zzb ARG'. Only where the signature, on one line, gives that position a closed name T for its type.
  H   ONE argument becomes a hole '?': a sketch. HU: the same with U.
  V   U, and ONE FIELD P inside an argument that is a constructor's form is VARIED and decided late: a blank 'zzb' stands for it, and the
      NEXT ARGUMENT L of the same call decides it as '(c P)': '(zzsame zzb (c P) L zzjr)'. Only where the constructor's line gives the field
      a closed type T that has a constructor 'c : T → T'. VA: the same, decided after the right-hand side. VW: '(c P)' written outright.
      These three say something else than their source, and the varied program need not be a right one. So they are for holding one antt
      against another, twin by twin; VW shows what is said of the varied program with nothing left blank.

A twin is not always a right text. Which hypothesis a call means is read from the call's TEXT, so S, B, H and HU at the argument on
which the call descends are no recursive calls at all; a dimension cannot be wrapped. So the test to make of a change
is "as before, or better", twin by twin, and not "admitted".

OUT gets the twins and MANIFEST.tsv: twin, source, mode, line, the argument.
Environment: ANY=1 takes every text, not only those whose first line says 'expect: accept'. MAX=n takes at most n arguments a file,
spread evenly over its calls. MODES=U,S takes those modes alone."""

import os
import re
import resource
import sys
from collections import Counter

Z = (
    "data ZZ0 : Type 0 where\n  zz0c : ZZ0\n  zz1c : ZZ0\n\ndata ZZI (a : ZZ0) : ZZ0 → Type 0 where\n  zzrf : ZZI a a\n\nzzdd : ZZ0 → ZZ0\nzzdd x = x\n\n"
    "abbrev zzidw {ℓ} : {A : Type ℓ} → ZZ0 → A → A\nzzidw zz0c x = x\nzzidw zz1c x = x\n\nabbrev zzsq {ℓ} : {A : Type ℓ} → {b : ZZ0} → A → ZZI b zz0c → A\nzzsq x p = x\n\n"
    "data ZZJ {ℓ} {A : Type ℓ} (a : A) : A → Type ℓ where\n  zzjr : ZZJ a a\n\nabbrev zzsame {ℓ κ} : {A : Type ℓ} {B : Type κ} → (b x : B) → A → ZZJ b x → A\nzzsame b x r p = r\n\n"
)
STOP = {
    "in",
    "where",
    "=",
    "↦",
    "→",
    "of",
    "λ",
    "let",
    "elim",
    ":",
    "×",
    "≡",
    "then",
    "else",
}
HEAD = "let zz00 : ZZ0 = unfold zzdd in zz0c in "
MODES = set(os.environ.get("MODES", "").split(",")) - {""}
# (not the blocks 'mod _' and 'module _', and not the signature of a name 'from')
HEADER_LINE = re.compile(
    r"((unfoldable|pub) )*(use|from(?! [:{])|mod|module) (?!_([ ({]|$))"
)


def args(s, i):
    res = []
    while i < len(s):
        while i < len(s) and s[i] == " ":
            i += 1
        if i >= len(s):
            break
        c = s[i]
        if c in "({⦃":
            cl = {"(": ")", "{": "}", "⦃": "⦄"}[c]
            d = 0
            j = i
            while j < len(s):
                if s[j] == c:
                    d += 1
                elif s[j] == cl:
                    d -= 1
                    if d == 0:
                        break
                j += 1
            if j >= len(s):
                break
            j += len(
                re.match(r"(?:\.[^\s(){}\[\],|;.]+)*", s[j + 1 :]).group(0)
            )  # (g x).f is one argument
            res.append((i, j + 1))
            i = j + 1
            continue
        m = re.match(r"[^\s(){}⦃⦄\[\],|;]+", s[i:])
        if not m or m.group(0) in STOP:
            break
        res.append((i, i + len(m.group(0))))
        i += len(m.group(0))
    return res


def after_the_header(lines):
    """the line before which a declaration may be put: after the leading comments and the header's last line, with the lines over which that goes on"""
    h = 0
    while h < len(lines) and (lines[h].startswith("--") or not lines[h].strip()):
        h += 1
    i = h
    while i < len(lines):
        ln = lines[i]
        if HEADER_LINE.match(ln) and top_eq(ln) < 0:
            d = opened(ln)
            while i + 1 < len(lines) and (d > 0 or lines[i + 1].startswith(" ")):
                i += 1
                d += opened(lines[i])
            h = i + 1
        elif ln.strip() and not ln.startswith("--"):
            break
        i += 1
    return h


def opened(ln):
    return sum(ln.count(c) for c in "({") - sum(ln.count(c) for c in ")}")


def project_for(text):
    """the project file of a library whose Lib.antt is the text: a line 'mod M … where' names the library"""
    lines = text.split("\n")
    header = "\n".join(l.split(" --")[0] for l in lines[: after_the_header(lines)])
    own = re.search(r"^mod «?([^\s({»]+)(?:.|\n[ )}])*\swhere *$", header, re.M)
    return '{"name": "%s", "src": "."}\n' % (own[1] if own else "scratch")


def top_eq(ln):
    """where the clause's own ' = ' stands: outside every bracket"""
    d = 0
    for i, c in enumerate(ln):
        if c in "({⦃[":
            d += 1
        elif c in ")}⦄]":
            d -= 1
        elif d == 0 and ln.startswith(" = ", i):
            return i
    return -1


def simple_domains(sig):
    """the explicit argument types of a one-line signature, in order: the type's text where it is one closed name, else None"""
    parts, d, cur = [], 0, ""
    for tok in re.split(r"(\s→\s)", sig):
        if tok.strip() == "→" and d == 0:
            parts.append(cur.strip())
            cur = ""
            continue
        d += sum(tok.count(c) for c in "({⦃[") - sum(tok.count(c) for c in ")}⦄]")
        cur += tok
    res, bound = [], set()
    for p in parts:
        if p.startswith(("{", "⦃")):
            bound.update(re.findall(r"[^\s{}⦃⦄:]+", p.split(":")[0]))
            continue
        m = re.match(r"^\(([^:()]+):\s*([^\s()]+)\)$", p)
        if m:
            names = m.group(1).split()
            res += [m.group(2) if m.group(2) not in bound else None] * len(names)
            bound.update(names)
            continue
        res.append(p if re.match(r"^[^\s(){}]+$", p) and p not in bound else None)
    return res


def calls(ln):
    """[(a, b)]: the spans of the explicit arguments of the recursive calls in a one-line clause"""
    m = re.match(r"^([^\s=:(){}]+)\s(.*?)\s=\s(.*)$", ln)
    eq = top_eq(ln)
    if not m or eq < 0:
        return None
    name = m.group(1)
    res = []
    found = False
    for mm in re.finditer(
        r"(?:^|(?<=[\s(]))" + re.escape(name) + r"(?=\s)", ln[eq + 3 :]
    ):
        found = True
        k = 0
        for a, b in args(ln, eq + 3 + mm.end()):
            t = ln[a:b]
            if t.startswith(("{", "⦃")):
                continue
            k += 1
            if t in ("_", "?"):
                continue
            res.append((a, b, name, k - 1))
    return res if found else None


def cases():
    rest = "\n\n-- c\nf : A\n"
    headers = [
        "use a.B.{\n  c,\n}\nunfoldable pub use a.D.*\nmodule {ℓ}\n    (x : A)\nuse (a.E x) as F",
        "from a.B use\n    c\nunfoldable pub from a.D use *\nmod M {ℓ}\n    (x : A) where\nuse a.E x as F",
        "mod C\n\nfrom a.B {x = y} use c",
    ]
    wrong = [
        h
        for h in headers
        if after_the_header((h + rest).split("\n")) != h.count("\n") + 1
    ]
    firsts = ("module _ (x : A) where", "mod _ (x : A) where", "mod _", "from : A")
    wrong += [
        first
        for first in (*firsts, "from {ℓ} : A", "from x = x")
        if after_the_header(["use a.B", first, "  f : A"]) != 1
    ]
    names = [re.search(r': "(.*?)"', project_for(h + rest))[1] for h in headers]
    if names != ["scratch", "M", "scratch"]:
        wrong.append(str(names))
    sys.exit("\n".join(wrong) or print("twins.py: its own cases pass"))


def main():
    if sys.argv[1:] == ["--cases"]:
        cases()
    resource.setrlimit(resource.RLIMIT_AS, (2_000_000_000, 2_000_000_000))
    out, roots = sys.argv[1], sys.argv[2:]
    os.makedirs(out, exist_ok=True)
    files = sorted(
