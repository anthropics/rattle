#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# gen7.py OUTDIR: groups of spellings over mixed index places, dependent one-element indices, parameters, goals naming the index, mutual pairs.
import os
import random
import sys

OUT = sys.argv[1]
PRE = r"""data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Sm (A : Type 0) (a : A) : A → Type 0 where
  sm : Sm A a a

data Q : ℕ → Type 0 where
  qq : (n : ℕ) → Q n

record RR : Type 0 where
  a : ⊤
  b : ⊤

record Rn (n : ℕ) : Type 0 where

record CR : Type 0 where
  c : ⊤

kdU : ℕ → ⊤
kdU n = record {}

abbrev kbU : ℕ → ⊤
kbU n = record {}

kdX : ℕ → ⊤ × ⊤
kdX n = (record {} , record {})

abbrev kbX : ℕ → ⊤ × ⊤
kbX n = (record {} , record {})

kdF : ℕ → ℕ → ⊤
kdF n x = record {}

abbrev kbF : ℕ → ℕ → ⊤
kbF n x = record {}

kdR : ℕ → RR
kdR n = record { a = record {} ; b = record {} }

abbrev kbR : ℕ → RR
kbR n = record { a = record {} ; b = record {} }

kdD : (n : ℕ) → ℕ → Rn n
kdD n m = record {}

abbrev kbD : (n : ℕ) → ℕ → Rn n
kbD n m = record {}

kdG : (n : ℕ) → ℕ → Fin n → ⊤
kdG n m x = record {}

abbrev kbG : (n : ℕ) → ℕ → Fin n → ⊤
kbG n m x = record {}

"""


# place kinds. 'N' ordinary. others one element. prev = the term of the nearest earlier N place, for D and G.
def ty(k, prev):
    return {
        "U": "⊤",
        "X": "⊤ × ⊤",
        "F": "ℕ → ⊤",
        "R": "RR",
        "D": "Rn %s" % prev,
        "G": "Fin %s → ⊤" % prev,
    }[k]


def canon(k):
    return {
        "U": "record {}",
        "X": "(record {} , record {})",
        "F": "λ _. record {}",
        "R": "record { a = record {} ; b = record {} }",
        "D": "record {}",
        "G": "λ _. record {}",
    }[k]


def spelled(k, s, prev, i, w):
    # s: C canonical, V variable, A application of a variable, K definition, B abbreviation, E eta-expansion of a variable, H a half
    if s == "C":
        return canon(k), None
    if s == "V":
        return "v%d" % i, ("v%d" % i, ty(k, prev))
    if s == "A":
        if k in "DG":
            return "a%d %s %s" % (i, prev, w), (
                "a%d" % i,
                "(m : ℕ) → ℕ → %s" % ty(k, "m"),
            )
        return "a%d %s" % (i, w), ("a%d" % i, "ℕ → (%s)" % ty(k, prev))
    if s in "KB":
        h = "kd" if s == "K" else "kb"
        if k == "U":
            return "%sU %s" % (h, w), None
        if k == "X":
            return "%sX %s" % (h, w), None
        if k == "F":
            return "%sF %s" % (h, w), None
        if k == "R":
            return "%sR %s" % (h, w), None
        if k == "D":
            return "%sD %s %s" % (h, prev, w), None
        if k == "G":
            return "%sG %s %s" % (h, prev, w), None
    if s == "E":
        if k == "X":
            return "(v%d.0 , v%d.1)" % (i, i), ("v%d" % i, ty(k, prev))
        if k == "F" or k == "G":
            return "λ x. v%d x" % i, ("v%d" % i, ty(k, prev))
        if k == "R":
            return "record { a = v%d.a ; b = v%d.b }" % (i, i), (
                "v%d" % i,
                ty(k, prev),
            )
    raise KeyError


SP = {
    "U": "CVAKB",
    "X": "CVAKBE",
    "F": "CVAKBE",
    "R": "CVAKBE",
    "D": "CVAKB",
    "G": "CVAKBE",
}
PT = {"p": "⊤", "q": "ℕ × ⊤", "r": "ℕ"}


def family(fid, places, target, param=None):
    """data declaration. target: g generic index, c canonical own index at one-element places of c0"""
    n = len(places)
    # telescope with names
    names = ["i%d" % j for j in range(n)]
    prevs = []
    p = None
    for j, k in enumerate(places):
        prevs.append(p)
        if k in "NSZ":
            p = names[j]
    tele = " → ".join(
        "(%s : %s)" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
        for j, k in enumerate(places)
    )

    def impl(suffix=""):
        return " ".join(
            "{%s%s : %s}"
            % (
                names[j],
                suffix,
                "ℕ" if k in "NSZ" else ty(k, (prevs[j] + suffix) if prevs[j] else None),
            )
            for j, k in enumerate(places)
        )

    args = " ".join(names)
    F = "F" + fid
    pd = " (pp : %s)" % PT[param] if param else ""
    F0 = F
    if param:
        F = F + " pp"
    s = "data %s%s : %s → Type 0 where\n" % (F0, pd, tele)
    if target in "gi":
        s += "  c0%s : %s → %s %s\n" % (fid, impl(), F, args)
    else:
        ns = [nm for nm, k in zip(names, places, strict=False) if k in "NSZ"]
        b = " ".join("{%s : ℕ}" % x for x in ns)
        a = " ".join(
            nm if k in "NSZ" else "(%s)" % canon(k)
            for nm, k in zip(names, places, strict=False)
        )
        s += "  c0%s : %s%s%s %s\n" % (fid, b, " → " if b else "", F, a)
    # recursive: N places shift by suc; one-element places of dependent type re-bound
    # c1 : {fields at j} → F j.. → F (suc j..) ...
    fields = []
    for j, k in enumerate(places):
        if k in "NSZ":
            fields.append("{%s : ℕ}" % names[j])
        elif k in "UXFR":
            fields.append("{%s : %s}" % (names[j], ty(k, None)))
    # dependent places: the field's own is at prev, target's is at suc prev: use the canonical at target
    inner = " ".join(
        names[j] if k in "NSZUXFR" else "(%s)" % canon(k) for j, k in enumerate(places)
    )
    outer = " ".join(
        ("(suc %s)" % names[j])
        if (k in "NS" and target != "i")
        else (names[j] if k in "NSZUXFR" else "(%s)" % canon(k))
        for j, k in enumerate(places)
    )
    s += "  c1%s : %s%s%s %s → %s %s\n" % (
        fid,
        " ".join(fields),
        " → " if fields else "",
        F,
        inner,
        F,
        outer,
    )
    return s


def sigargs(places, sp, fid, param=None):
    """for one spelling assignment: binders (in order), the index terms, prev bookkeeping. Every N place is a variable nJ."""
    binders = [("w", "ℕ")]
    terms = []
    prev = None
    for j, k in enumerate(places):
        if k == "N":
            binders.append(("n%d" % j, "ℕ"))
            terms.append("n%d" % j)
            prev = "n%d" % j
        elif k == "S":
            binders.append(("n%d" % j, "ℕ"))
            terms.append("(suc n%d)" % j)
            prev = "(suc n%d)" % j
        elif k == "Z":
            terms.append("zero")
            prev = "zero"
        else:
            t, b = spelled(k, sp[j], prev, j, prev or "w")
            if b:
                binders.append(b)
            terms.append("(%s)" % t if " " in t else t)
    if param:
        last = prev or "w"
        L = next((x for x in sp if x != "-"), "C")
        if param == "p":
            if L == "C":
                pt = "record {}"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "ap %s" % last
        elif param == "q":
            if L == "C":
                pt = "w , record {}"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "w , ap %s" % last
        elif param == "r":
            binders.append(("gp", "⊤ → ℕ"))
            if L == "C":
                pt = "gp (record {})"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "gp (ap %s)" % last
        terms = ["(%s)" % pt] + terms
    return binders, terms


def sig(name, binders, extra, res):
    bs = " ".join("(%s : %s)" % b for b in binders)
    return "%s : %s → %s%s\n" % (name, bs, extra, res)


DEP = {}


def gen_group(fid, places, kind, goal, sp, gname, F, param=None):
    binders, terms = sigargs(places, sp, fid, param)
    ty_ = F + " " + " ".join(terms)
    lhs = " ".join(b[0] for b in binders)
    c0 = "c0" + fid
    c1 = "c1" + fid
    if goal == "n":
        res = "ℕ"
        b0 = "zero"
        b1 = lambda rec: "suc (%s)" % rec if rec else "suc zero"
    elif goal == "q":
        res = "H" + fid + " " + " ".join(terms[1:] if param else terms)
        b0 = "h" + fid
        b1 = lambda rec: "h" + fid
    elif goal == "v":
        res = "Sm (%s) v v" % ty_
        b0 = "sm"
        b1 = lambda rec: "sm"
    name = gname
    depv = {"v%d" % j for j, k in enumerate(places) if k in "DG"}
    rec_args = " ".join(
        "_" if (b[0].startswith("n") or b[0] in depv) else b[0] for b in binders
    )
    if kind == "c":
        if goal != "n":
            return None
        s = sig(name, binders, "", "(%s) → ℕ" % ty_ if False else "")
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        return s
    if kind == "w":
        if goal != "n":
            return None
        s = (
            "abbrev "
            + name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        two = "(suc (suc zero))"
        one = "(suc zero)"
        vals = []
        for b in binders:
            if b[0] == "w":
                vals.append("zero")
            elif b[0].startswith("n"):
                j = int(b[0][1:])
                vals.append(one if places[j] == "S" else two)
            elif b[0].startswith("v"):
                j = int(b[0][1:])
                vals.append("(%s)" % canon(places[j]))
            elif b[0].startswith("a"):
                if b[0] == "ap":
                    vals.append("(λ _. record {})")
                else:
                    j = int(b[0][1:])
                    vals.append(
                        "(λ _ _. %s)" % canon(places[j])
                        if places[j] in "DG"
                        else "(λ _. %s)" % canon(places[j])
                    )
            elif b[0] == "gp":
                vals.append("(λ _. zero)")
        s += (
            "\nzt"
            + name
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            % (name, " ".join(vals), c1, c1, c0, name)
        )
        return s
    if kind == "x":
        if goal != "n" or "S" in places:
            return None
        pats = " ".join(
            "{i%d = p%d}" % (j, j) for j, k in enumerate(places) if k == "N"
        )
        wr = []
        for b in binders:
            if b[0].startswith("n"):
                wr.append("p" + b[0][1:])
            elif b[0] in depv or b[0].startswith("v"):
                j = int(b[0][1:])
                wr.append("(%s)" % canon(places[j]))
            else:
                wr.append(b[0])
        s = (
            "abbrev "
            + name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s %s r) = suc (%s %s r)\n" % (
            name,
            lhs,
            c1,
            pats,
            name,
            " ".join(wr),
        )
        two = "(suc (suc zero))"
        vals = []
        for b in binders:
            if b[0] == "w":
                vals.append("zero")
            elif b[0].startswith("n"):
                vals.append(two)
            elif b[0].startswith("v"):
                j = int(b[0][1:])
                vals.append("(%s)" % canon(places[j]))
            elif b[0].startswith("a"):
                if b[0] == "ap":
                    vals.append("(λ _. record {})")
                else:
                    j = int(b[0][1:])
                    vals.append(
                        "(λ _ _. %s)" % canon(places[j])
                        if places[j] in "DG"
                        else "(λ _. %s)" % canon(places[j])
                    )
            elif b[0] == "gp":
                vals.append("(λ _. zero)")
        s += (
            "\nzt"
            + name
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            % (name, " ".join(vals), c1, c1, c0, name)
        )
        return s
    if kind == "l":
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (v : "
            + ty_
            + ") → "
            + res
            + "\n"
        )
        s += "%s %s = elim [ %s ↦ %s | %s r ↦ %s ]\n" % (
            name,
            lhs,
            c0,
            b0,
            c1,
            b1(None),
        )
        return s
    if kind == "k":
        if goal != "n":
            return None
