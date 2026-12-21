#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# gens.py OUT SEED LIMIT PERFILE: families for the claim "what is admitted stays admitted under a substitution for the variables bound OUTSIDE a declaration".
# Run by itself it writes the first grid; gensw.py imports it for the other sets.
# A family: one base text (a declaration in a 'mod _ (..) where' block, or a 'where' helper) and its instances.
import json
import os
import random
import re
import sys

TOK = re.compile(r"(\s+|[(){}.;,])")


def toks(s):
    return [t for t in TOK.split(s) if t != ""]


def words(s):
    return [t for t in toks(s) if not t.isspace()]


def rep_of(term):
    return term if len(words(term)) == 1 else "(" + term + ")"


def subst(text, name, term):
    r = rep_of(term)
    return "".join(r if t == name else t for t in toks(text))


def is_instance(base, inst, name, term):
    # an independent walk over the two finished texts: equal token for token, but that each NAME stands as the term
    b, i, r, j = toks(base), toks(inst), toks(rep_of(term)), 0
    for t in b:
        if t == name:
            if i[j : j + len(r)] != r:
                return False
            j += len(r)
        else:
            if j >= len(i) or i[j] != t:
                return False
            j += 1
    return j == len(i)


TAU = {"N": "ℕ", "P": "ℕ × ℕ", "U": "⊤", "V": "oA", "S": "S1"}


def pre_sort(s):
    PV = " (A : Type 0)" if s == "V" else ""
    ta = " A" if s == "V" else ""
    t = "A" if s == "V" else TAU[s]
    tp = t if len(words(t)) == 1 else "(" + t + ")"
    return f"""
data H{s}{PV} : {tp} → Type 0 where
  h{s} : (m : {t}) → H{s}{ta} m

data A{s}{PV} : {tp} → Type 0 where
  a{s}0 : (m : {t}) → ℕ → A{s}{ta} m
  a{s}1 : (m : {t}) → A{s}{ta} m → A{s}{ta} m

data B{s}{PV} : {tp} → {tp} → Type 0 where
  b{s}0 : (m k : {t}) → ℕ → B{s}{ta} m k
  b{s}1 : (m k : {t}) → B{s}{ta} m k → B{s}{ta} m k

data Bd{s}{PV} : {tp} → {tp} → Type 0 where
  bd{s}0 : (m k : {t}) → ℕ → Bd{s}{ta} m k
  bd{s}1 : (m : {t}) → Bd{s}{ta} m m

data C{s}{PV} (p : {t}) : {tp} → Type 0 where
  c{s}0 : (m : {t}) → ℕ → C{s}{ta} p m
  c{s}1 : (m : {t}) → C{s}{ta} p m → C{s}{ta} p m

data Cd{s}{PV} (p : {t}) : {tp} → Type 0 where
  cd{s}0 : (m : {t}) → ℕ → Cd{s}{ta} p m
  cd{s}1 : H{s}{ta} p → Cd{s}{ta} p p

data D{s}{PV} (p : {t}) : Type 0 where
  d{s}0 : H{s}{ta} p → D{s}{ta} p
  d{s}1 : A{s}{ta} p → D{s}{ta} p → D{s}{ta} p

data E{s}{PV} (p : {t}) : Type 0 where
  e{s}0 : {tp} → E{s}{ta} p
  e{s}1 : (t : {t}) (i : 𝕀) → E{s}{ta} p [ i = 0 ↦ e{s}0 t | i = 1 ↦ e{s}0 p ]
"""


PRE = (
    """data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

data ⊥ : Type 0 where

record R (n : ℕ) : Type 0 where

kI : 𝕀 → ℕ
kI i = zero

kF : 𝔽 → ℕ
kF φ = zero

data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]
"""
    + "".join(pre_sort(s) for s in "NPUVS")
    + """
data FN : ℕ → Type 0 where
  fN0 : FN zero
  fN1 : (m : ℕ) → ℕ → FN m → FN (suc m)

data GN : ℕ → ℕ → Type 0 where
  gN0 : (m : ℕ) → GN m zero
  gN1 : (m : ℕ) → GN m m → GN m (suc m)

data ZN : ℕ → Type 0 where
  zN0 : ZN zero

data TN : ℕ → ℕ → ℕ → Type 0 where
  tN0 : (m k j : ℕ) → TN (suc m) (suc k) (suc j)
  tN1 : (m k : ℕ) → TN m k zero

data LN (p : ℕ) : Type 0 where
  lN0 : FN p → LN p

data RN : (n : ℕ) → R n → Type 0 where
  rN0 : (m : ℕ) (r : R m) → ℕ → RN m r
  rN1 : (m : ℕ) (r : R m) → RN m r → RN m r

data SN : (n : ℕ) → R n → Type 0 where
  sN0 : (m : ℕ) → ℕ → SN m (record {})

data FP : (ℕ × ℕ) → Type 0 where
  fP0 : (a b : ℕ) → ℕ → FP (a , b)
  fP1 : (a b : ℕ) → FP (a , b) → FP (a , b)

data GP : (ℕ × ℕ) → Type 0 where
  gP0 : (a : ℕ) → GP (a , a)

data FU : ⊤ → Type 0 where
  fU0 : ℕ → FU (record {})
  fU1 : (m : ⊤) → FU m → FU (record {})
"""
)


# a constructor: (name, fields, indices). A field: (variable, kind, indices of a recursive field). Kinds: x an index-sorted variable, n ℕ, r recursive,
# a a field at A p, h a field at H p, f a field at FN p, w a field at R m, i a dimension. P0 is the first parameter as the match's type has it.
def fams(s):
    F = {
        "A": (
            0,
            1,
            [
                (f"a{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"a{s}1", [("m", "x"), ("x", "r", ["m"])], ["m"]),
            ],
        ),
        "B": (
            0,
            2,
            [
                (f"b{s}0", [("m", "x"), ("k", "x"), ("j", "n")], ["m", "k"]),
                (
                    f"b{s}1",
                    [("m", "x"), ("k", "x"), ("x", "r", ["m", "k"])],
                    ["m", "k"],
                ),
            ],
        ),
        "Bd": (
            0,
            2,
            [
                (f"bd{s}0", [("m", "x"), ("k", "x"), ("j", "n")], ["m", "k"]),
                (f"bd{s}1", [("m", "x")], ["m", "m"]),
            ],
        ),
        "C": (
            1,
            1,
            [
                (f"c{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"c{s}1", [("m", "x"), ("x", "r", ["m"])], ["m"]),
            ],
        ),
        "Cd": (
            1,
            1,
            [
                (f"cd{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"cd{s}1", [("g", "h")], ["P0"]),
            ],
        ),
        "D": (
            1,
            0,
            [
                (f"d{s}0", [("g", "h")], []),
                (f"d{s}1", [("y", "a"), ("x", "r", [])], []),
            ],
        ),
        "E": (
            1,
            0,
            [(f"e{s}0", [("t", "x")], []), (f"e{s}1", [("t", "x"), ("i", "i")], [])],
        ),
    }
    if s == "N":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fN0", [], ["zero"]),
                        ("fN1", [("m", "x"), ("j", "n"), ("x", "r", ["m"])], ["suc m"]),
                    ],
                ),
                "G": (
                    0,
                    2,
                    [
                        ("gN0", [("m", "x")], ["m", "zero"]),
                        ("gN1", [("m", "x"), ("x", "r", ["m", "m"])], ["m", "suc m"]),
                    ],
                ),
                "Z": (0, 1, [("zN0", [], ["zero"])]),
                "T": (
                    0,
                    3,
                    [
                        (
                            "tN0",
                            [("m", "x"), ("k", "x"), ("j", "x")],
                            ["suc m", "suc k", "suc j"],
                        ),
                        ("tN1", [("m", "x"), ("k", "x")], ["m", "k", "zero"]),
                    ],
                ),
                "L": (1, 0, [("lN0", [("y", "f")], [])]),
                "R": (
                    0,
                    2,
                    [
                        ("rN0", [("m", "x"), ("r", "w"), ("j", "n")], ["m", "r"]),
                        (
                            "rN1",
                            [("m", "x"), ("r", "w"), ("x", "r", ["m", "r"])],
                            ["m", "r"],
                        ),
                    ],
                ),
                "S": (0, 2, [("sN0", [("m", "x"), ("j", "n")], ["m", "record {}"])]),
            }
        )
    if s == "P":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fP0", [("a", "n"), ("b", "n"), ("j", "n")], ["(a , b)"]),
                        (
                            "fP1",
                            [("a", "n"), ("b", "n"), ("x", "r", ["(a , b)"])],
                            ["(a , b)"],
                        ),
                    ],
                ),
                "G": (0, 1, [("gP0", [("a", "n")], ["(a , a)"])]),
            }
        )
    if s == "U":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fU0", [("j", "n")], ["record {}"]),
                        ("fU1", [("m", "x"), ("x", "r", ["m"])], ["record {}"]),
                    ],
                ),
            }
        )
    return F


FILLS = {
    "A": ["X", "n", "K", "Q", "J", "M", "L"],
    "B": ["Xn", "nX", "XY", "XX", "nk", "XK", "XJ"],
    "Bd": ["Xn", "nX", "XY", "XX", "nk"],
    "C": ["Xn", "nX", "XX", "XY", "XK", "Kn", "XJ", "XM", "XL", "Jn", "Mn", "Ln"],
    "Cd": ["Xn", "nX", "XX", "XY"],
    "D": ["X", "K", "Q", "J", "M", "L"],
    "E": ["X", "K", "Q", "J", "M", "L"],
    "F": ["X", "n", "K", "Q"],
    "G": ["Xn", "nX", "XY", "X", "Q", "K"],
    "Z": ["K", "X"],
    "T": ["XYZ", "XnZ", "nXZ", "XXZ", "KYZ"],
    "L": ["X", "K"],
    "R": ["XW", "nw", "XE", "KE"],
    "S": ["XW", "nw", "XE"],
}

KFORM = {"N": "suc ox", "P": "(ox.1 , ox.0)", "S": "loop oi"}


def fill_term(s, c, place0):
    if c == "X":
        return "ox"
    if c == "Y":
        return "oy"
    if c == "n":
        return "n"
    if c == "k":
        return "n2"
    if c == "K":
        return KFORM.get(s)
    if c == "Q":
        return "(oa , ob)" if s == "P" else None  # a pair of two outer variables at ℕ
    if c == "Z":
        return "zero"
    if c == "W":
        return "ow"
    if c == "w":
        return "r0"
    if c == "E":
        return "record {}"
    if c == "J":
        return "coe 0 oi (_. ℕ) ox" if s == "N" else None
    if c == "M":
        return "hcom 0 1 ox [ oφ ↦ _. ox ]" if s == "N" else None
    if c == "L":
        return "hcom 0 1 ox [ oi = 0 ↦ _. ox ]" if s == "N" else None
    # three letters of the widening; no fill of the old grid has them
    if c == "H":
        return (
            "hh oa n" if s == "N" else None
        )  # a known function at an outer variable and an own binder
    if c == "O":
        return "of n" if s == "N" else None  # an outer function at an own binder
    if c == "P":
        return (
            "hs nn ox" if s == "S" else None
        )  # an outer point of the circle beneath a function that is stuck on an own binder at 'loop'


def par(t):
    return (
        t
        if len(words(t)) == 1 or (t.startswith("(") and t.endswith(")"))
        else "(" + t + ")"
    )


def head(t):
    w = [x for x in words(t) if x != "("]
    return w[0] if w and w[0] in ("zero", "suc") else None


FLAGS = {}
GOALS = ["c", "o", "q", "i", "b", "e", "f", "g", "h"]
FORMS = ["cl", "cr", "cn", "cm", "le", "lh", "ln", "lm", "te", "th", "tn", "tm"]


def mk_decl(s, fam, fill, goal, form):  # noqa: C901 (a branch for each goal and form)
    F = fams(s)
    if fam not in F:
        return None
    np_, ni, ctors = F[fam]
    if len(fill) != np_ + ni:
        return None
    ta = " oA" if s == "V" else ""
    terms = []
    for c in fill:
        t = fill_term(s, c, terms[0] if terms else None)
        if t is None:
            return None
        terms.append(t)
    P0 = terms[0] if np_ else None
    idx = terms[np_:]
    tau = TAU[s]
    own = []
    for c, t in zip(fill, terms, strict=False):
        if c in "nk" and (t, tau) not in own:
            own.append((t, tau))
        if c == "w":
            own.append((t, "R " + par(terms[0])))
        if c in "HO" and ("n", tau) not in own:
            own.append(("n", tau))
        if c == "P" and ("nn", "ℕ") not in own:
            own.append(("nn", "ℕ"))
    outer_terms = [t for c, t in zip(fill, terms, strict=False) if c in "XYKQJMLHOP"]
    ot = outer_terms[0] if outer_terms else "ox"
    H = f"H{s}{ta}"
    h = f"h{s}"
    if goal == "c":
        G = "ℕ"
    elif goal in "oq":
        G = f"{H} {par(ot)}"
    elif goal == "e":
        G = "(j3 : 𝕀) → S1 [ j3 = 0 ↦ loop oi ]"
    elif goal == "f":
        G = "[ oφ ] → ℕ"
    elif goal == "g":
        G = "HN (hcom 0 1 o0 [ oφ ↦ _. o0 ])"
    elif goal == "h":
        G = "HN (hcom 0 1 o0 [ oi = 0 ↦ _. o0 ])"
    else:
        if not ni:
            return None
        G = f"{H} {par(idx[0])}"
    if goal == "q":
        own.append(("q", G))
    if not any(c in "XYKQWJMLHOP" for c in fill) and goal not in "oqefgh":
        return None
    ST = f"{fam}{s}{ta} " + " ".join(par(t) for t in terms)

    def inst(t):
        return t.replace("P0", P0) if P0 else t

    def possible(c):
        return not any(
            head(inst(a)) and head(b) and head(inst(a)) != head(b)
            for a, b in zip(c[2], idx, strict=False)
        )

    mode = form[1]
    live = [c for c in ctors if possible(c)]
    # does a case's index equation bear on a bare outer variable otherwise than by giving it to a variable of the constructor's? (by shape, not by antt)
    flag = set()
    fidx = fill[np_:]
    for c in live:
        fv = [x[0] for x in c[1]]
        for pl, (a, fc) in enumerate(zip(c[2], fidx, strict=False)):
            if fc not in "XYW":
                continue
            if a == "P0":
                flag.add("same" if P0 == idx[pl] else "param")
            elif a not in fv:
                flag.add("con")
            else:
                for p2, a2 in enumerate(c[2]):
                    if p2 != pl and a2 == a:
                        if fidx[p2] in "nkw":
                            pass
                        elif idx[p2] == idx[pl]:
                            flag.add("same")
                        elif fidx[p2] in "XYW":
                            flag.add("rep")
                        else:
                            flag.add("con")
    if (
        mode == "m"
        and np_
