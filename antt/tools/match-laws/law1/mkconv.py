#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""mkconv.py ROOT LABEL [SET ...]: writes, from a set and a label's verdicts, a sister set SET.conv.LABEL.

Each folder of the sister set is the set's text, unchanged, and after it, for each group with two or more members admitted
under LABEL, the questions of Law 1's second half. Compare each admitted member with the first admitted one (n-1 pairs):

  lawe<N>: under the binders of both members, LawId T (f1 args) (fk args) by lawrefl, 'unfolding f1 fk'   the question
  laws<N>: the question's type, as a function from itself to itself                                       is the question well typed?
  lawq<N>: fk, unapplied, at the whole type of the first                                                 do the types convert as they stand?
  lawc<M>: for each member, LawId against a renamed copy of its own text (lawh<M>)                        can the question be put at all?

A mutual block's functions are not spellings of one another, whatever their names: a member is compared with the first member at its own place in
its block, so partners never meet. law-index.json says of each pair whether the two texts are the same up to the names of variables ('text') and
whether they were read with the same definitions unfolded ('regime').

'unfolding' asks for the clauses of an abstract definition in the question alone, so no member's text is touched. (The earlier
reviewer marked both sides 'abbrev'. 'abbrev' works on a recursive function but is refused in a 'mutual' block; 'unfolding'
works in both.) law-index.json holds every pair, its lines, the kind of match, and the pairs NOT ASKED with their reasons.
Prints one line a set: folders, groups with two admitted, pairs written, pairs not asked.
"""

import collections
import json
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .sets import SETS
    from .verdicts import groups, load
except ImportError:  # run by its path
    from sets import SETS
    from verdicts import groups, load

PRELUDE = """
data LawId {ℓ} (A : Type ℓ) (a : A) : A → Type ℓ where
  lawrefl : LawId A a a
"""
SIG = re.compile(
    r"^((?:(?:abbrev|unfoldable|pub)\s+)*)(\S+)(\s*\{[^}]*\})?\s*:(?=\s|$)"
)
OPEN = {"(": ")", "{": "}", "[": "]"}


class Def:
    pass


def indent(l):
    return len(l) - len(l.lstrip(" "))


def close_of(s, i):
    """The index of the bracket that closes the one at s[i], or -1."""
    st = []
    for j in range(i, len(s)):
        c = s[j]
        if c in OPEN:
            st.append(OPEN[c])
        elif st and c == st[-1]:
            st.pop()
            if not st:
                return j
    return -1


def split_colon(inner):
    """'n z : ℕ' gives (['n', 'z'], 'ℕ'); None if no colon stands at depth 0 or the left side is not names."""
    d = 0
    for j, c in enumerate(inner):
        if c in OPEN:
            d += 1
        elif c in ")}]":
            d -= 1
        elif (
            c == ":"
            and d == 0
            and (j == 0 or inner[j - 1] == " ")
            and (j + 1 == len(inner) or inner[j + 1] == " ")
        ):
            names = inner[:j].split()
            if not names or any(re.search(r"[()\[\]{}]", n) for n in names):
                return None
            return names, inner[j + 1 :].strip()
    return None


def binders(s):
    """Leading named binders of a type: ([(name, type, implicit)], tail). Stops before a Σ, a line type, or '_'."""
    out, i = [], 0
    while True:
        while i < len(s) and s[i] == " ":
            i += 1
        if i >= len(s) or s[i] not in "({":
            break
        j = close_of(s, i)
        if j < 0:
            break
        sc = split_colon(s[i + 1 : j])
        if sc is None:
            break
        names, ty = sc
        rest = s[j + 1 :].lstrip(" ")
        if not (rest.startswith("→") or rest.startswith("(") or rest.startswith("{")):
            break
        if "_" in names or any(n in [b[0] for b in out] for n in names):
            break
        if ty == "𝕀" and rest.startswith("→") and re.search(r"\[[^\]]*\]\s*$", rest):
            break
        out += [(n, ty, s[i] == "{") for n in names]
        i = j + 1
        k = i
        while k < len(s) and s[k] == " ":
            k += 1
        if s[k : k + 1] == "→":
            i = k + 1
    tail = s[i:].strip()
    if tail.startswith("→"):
        tail = tail[1:].strip()
    return out, tail


def read_items(lines, a, b, ind, mods, mut, defs):
    i = a
    while i < b:
        l = lines[i]
        if not l.strip() or indent(l) != ind:
            i += 1
            continue
        j = i + 1
        while j < b and (not lines[j].strip() or indent(lines[j]) > ind):
            j += 1
        head = l[ind:]
        if head.startswith("mutual"):
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            read_items(lines, i + 1, j, c, mods, (i, j), defs)
        elif head.startswith(("module ", "mod _")):
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            read_items(lines, i + 1, j, c, mods + [l], mut, defs)
        else:
            m = SIG.match(head)
            if m:
                d = Def()
                d.name = m.group(2)
                d.levels = (m.group(3) or "").strip().strip("{}").split()
                d.sig = " ".join(
                    x.strip() for x in [head[m.end() :]] + lines[i + 1 : j]
                ).strip()
                d.unf = []
                d.ind = ind
                d.mods = mods
                d.mut = mut
                d.first = i
                k = j
                # the clauses of a definition stand at its own indentation under its signature
                while k < b:
                    n = k
                    while n < b and not lines[n].strip():
                        n += 1
                    if n >= b or indent(lines[n]) != ind:
                        break
                    w = lines[n].split()
                    if w[0] == "unfolding":
                        d.unf += w[1:]
                    elif w[0] != d.name:
                        break
                    k = n + 1
                    while k < b and (not lines[k].strip() or indent(lines[k]) > ind):
                        k += 1
                d.last = k
                while not lines[d.last - 1].strip():
                    d.last -= 1
                j = k
                defs.setdefault(d.name, d)
        i = j


def read_defs(text):
    lines = text.split("\n")
    defs = {}
    read_items(lines, 0, len(lines), 0, [], None, defs)
    return lines, defs


TOK = r"(?<![^\s()\[\]{},;.])%s(?![^\s()\[\]{},;.])"


def word(w, s):
    return re.search(TOK % re.escape(w), s) is not None


def tokens(s):
    return set(re.split(r"[\s()\[\]{},;.]+", s))


def shape(d):
    """A member's shape: pre (unfold names), ctx [(name, type, implicit)], tail, levels; None and a reason if it cannot be asked."""
    s = d.sig
    pre = []
    m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
    while m:
        pre += m.group(1).split()
        s = s[m.end() :]
        m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
    ctx = []
    for h in d.mods:
        t = h.strip()
        t = t[t.index(" _") + 2 :] if " _" in t else None
        if t is None or t[-5:] != "where":
            return None, "a named module"
        t = t[:-5].strip()
        if t.startswith("{") and split_colon(t[1 : close_of(t, 0)]) is None:
            return None, "a module with level parameters"
        bs, tail = binders(t + " → X")
        if tail != "X":
            return None, "a module header not read"
        ctx += bs
    bs, tail = binders(s)
    own = set(b[0] for b in ctx)
    if own & set(b[0] for b in bs):
        return None, "a binder hides a module parameter"
    whole = (
        "".join(("{%s : %s} → " if i else "(%s : %s) → ") % (n, t) for n, t, i in ctx)
        + s
    )
    return (
        pre,
        ctx + bs,
        tail,
        whole,
        len(ctx),
    ), None  # the fifth: how many of the binders are module parameters (Γ)


def app(d, sh, name=None, rename=None):
    rename = rename or {}
    parts = [name or d.name]
    parts += ["{%s}" % l for l in d.levels]
    for n, t, imp in sh[1]:
        a = rename.get(n, n)
        parts.append("{%s = %s}" % (n, a) if imp else a)
    return " ".join(parts)


def same_binders(sh1, shk):
    """The same number of binders, implicit at the same places: without this lawq proves nothing, since an implicit binder is filled in by itself."""
    return [b[2] for b in sh1[1]] == [b[2] for b in shk[1]]


def aligned(sh1, shk):
    """Two members whose binders differ in name alone ('(f : ℕ)' and '(g : ℕ)') mean the same variables: {k's name: first's name}, or None."""
    b1, bk = sh1[1], shk[1]
    if len(b1) != len(bk) or [b[0] for b in b1] == [b[0] for b in bk]:
        return None
    ren = {k[0]: f[0] for f, k in zip(b1, bk, strict=False)}
    for f, k in zip(b1, bk, strict=False):
        t = k[1]
        for o, n in ren.items():
            t = re.sub(TOK % re.escape(o), "\0" + n, t)
        if t.replace("\0", "") != f[1] or f[2] != k[2]:
            return None
    return ren


def signature(name, levels, pre, ctx, body):
    lv = " {%s}" % " ".join(levels) if levels else ""
    p = "unfold %s in " % " ".join(pre) if pre else ""
    c = " ".join("(%s : %s)" % (n, t) for n, t in ctx)
    return "%s%s : %s%s%s" % (name, lv, p, c + " → " if c else "", body)


def lhs(name, ctx):
    return " ".join([name] + [n for n, t in ctx])


def question(name, levels, pre, ctx, unf, ty, rhs):
    out = [signature(name, levels, pre, ctx, ty)]
    if unf:
