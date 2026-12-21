#!/usr/bin/env python3
# Modified by Anthropic, 2026-12-13

"""Generate smalltt's ELABORATION benchmarks for antt and the per-test files for the other systems
(bench/cross/README.md, the gen_elab.py entry): the stlc_small and stlc_lessimpl families as one
copy and at 5k and 10k lines (96/192 and 40/80 copies of one block, as smalltt's GenTestFiles
makes them), the asymptotics file's vecTest, and depth series of its two metavariable-sharing
tests, pairTest and idTest (id applied to itself n times), up to smalltt's sizes. Every antt
definition but the tests is an `abbrev`, so that it unfolds as in the other systems. antt's blocks are
stlc_small.antt.block and stlc_lessimpl.antt.block beside this script
(surface language, implicits solved by the elaborator; a '§' marks where the copy number goes).
For Lean, Agda and smalltt the stlc files are Kovács's own, used whole (this only copies them
into OUT so that one directory holds a run's inputs); asymptotics is used whole for Lean and
Agda (only vecTest is live in their copies) and cut to one test per file for smalltt. Its
nine-definition prelude stays in the vecTest and pairTest figures for every system alike (base.*
is one declaration). Not generated: stlc (the variant with implicit function types inside the
Church algebra), which needs first-class implicit Π — absent from antt by design (decision (B)).

Usage: gen_elab.py SMALLTT_BENCH_DIR OUT_DIR      (keep OUT_DIR outside the antt source tree)
"""

import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
COPIES = {
    "stlc_small": {"": 1, "5k": 96, "10k": 192},
    "stlc_lessimpl": {"": 1, "5k": 40, "10k": 80},
}
PAIR_DEPTHS = [
    8,
    10,
    12,
    14,
    16,
    30,
]  # 30 is smalltt's size
ID_DEPTHS = [
    14,
    16,
    18,
    20,
    22,
    40,
]  # 40 is smalltt's size
VEC_LEN = 960

ANTT_ASYMP_PRELUDE = """-- smalltt bench/asymptotics (András Kovács) in the shape of his LEAN file: Church naturals,
-- Church length-indexed vectors whose algebra takes the length explicitly (smalltt's uses an
-- implicit function type there, which antt does not have), level-polymorphic Church pairs;
-- element/argument types and every length index are solved by the elaborator.
abbrev CNat : Type 1
CNat = (N : Type 0) → (N → N) → N → N

abbrev czero : CNat
czero = λ N s z. z

abbrev csuc : CNat → CNat
csuc a = λ N s z. s (a N s z)

abbrev Vec : Type 0 → CNat → Type 1
Vec A n = (W : CNat → Type 0) → ((m : CNat) → A → W m → W (csuc m)) → W czero → W n

abbrev nil : {A : Type 0} → Vec A czero
nil = λ W c z. z

abbrev cons : {A : Type 0} {n : CNat} → A → Vec A n → Vec A (csuc n)
cons x xs = λ W c z. c _ x (xs W c z)

abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P

abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a

data Unit : Type 0 where
  tt : Unit
"""


def antt_vec(n):
    # smalltt synthesizes vecTest's (and pairTest's) type; antt wants a signature, so the term is
    # let-bound (synthesized, as in smalltt) inside a definition of type Unit — here and in antt_pair
    return f"\nvecTest : Unit\nvecTest =\n  let v = {'(cons tt ' * n}nil{')' * n} in\n  tt\n"


def antt_pair(d):
    s = f"\npairTest{d} : Unit\npairTest{d} =\n  let x0 = dup tt in\n"
    for i in range(1, d + 1):
        s += f"  let x{i} = dup x{i - 1} in\n"
    return s + "  tt\n"


def antt_id(n):
    return f"\nidTest{n} : {{A : Type 0}} → A → A\nidTest{n} = {' '.join(['id'] * n)}\n"

