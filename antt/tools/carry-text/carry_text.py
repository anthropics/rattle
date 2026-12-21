#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Writes lib/native-text/src/TextLaws.antt and TextLemmas.antt, whole, from the SIGNATURES of lib/src/List.antt
and of lib/src/List/Basic.antt, whose lemmas that file passes on.

Run from the antt folder: python3 tools/carry-text/carry_text.py [--check] [--names] [ANTT-DIR]. See README.md beside this file.
Run `antt fmt` on what it writes. With --check it writes nothing, and exits 1 if either file has other words than it would write. With --names it also prints
the names of what it carries.
A pub signature is taken when it stands in a block "mod _ {ℓ} {A : Type ℓ} where", has no universe level of its own, its
name is not in NOT_LEMMAS, every word of it is a binder of its own or stands in VOCABULARY, and it states something (one of
the vocabulary's relations occurs in it). Its text goes into a field of
the record CoreListLaws with "List A" read as the structure's texts and "A" as Char, and into the export with "List A" as
String, "A" as Char and "length" as count. No proof is read or copied. It is tools/carry-nat/carry_nat.py's method.
"""

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
try:
    from ..antt_lines import chained, same_words, turned, unbroken, write
except ImportError:  # run by its path
    from antt_lines import chained, same_words, turned, unbroken, write

args = sys.argv[1:]
check = "--check" in args
args = [a for a in args if not a.startswith("--")]
root = args[0] if args else "."
lines = [
    chained(line)
    for f in ("List/Basic", "List")
    for line in unbroken(
        turned(open(root + "/lib/src/" + f + ".antt", encoding="utf-8").read())
    ).split("\n")
]

BLOCK = "mod _ {ℓ} {A : Type ℓ} where"
# what the structure TextStr, the numbers' NatStr, the section of TextLaws.antt and the imports give a meaning to
VOCABULARY = set(
    "List A [] ∷ ++ length IsPrefix IsSuffix IsInfix ℕ zero suc one + - ≤ < ≡ ≢ ¬ ⊥ ⊎ × ↔ Path → : ( ) { }".split()
)
# definitions, not statements. (The three relations have their counterparts in TextLaws.antt and in TextBridge.antt. A
# function into Char, carried, would run through the list.)
NOT_LEMMAS = set("length ◌++◌ IsPrefix IsSuffix IsInfix get_last head get_elem".split())
# Lemmas whose std signature does not determine an argument over the native operations, with the implicit arguments
# that the refusal names: each stands only under a native ++, count or +, which is sealed, and antt does not infer an implicit
# from under a call that cannot compute. The export takes them explicitly, in their places; at a use
# "_" fills them in. One missing here makes the check of lib/native-text fail.
EXPLICIT = {
    "ne-nil_of_length-eq-add-one": "n",
    "IsSuffix-trans": "l₁",
    "IsSuffix-length-le": "l₁",
    "infix-cons": "l₁",
}
# std's defining clauses: they hold there by computation and have no lemma
CLAUSES = [
    ("nil-append", "(l : List A) → [] ++ l ≡ l", "λ l. refl"),
    (
        "cons-append",
        "(a : A) (l₁ l₂ : List A) → (a ∷ l₁) ++ l₂ ≡ a ∷ (l₁ ++ l₂)",
        "λ a l₁ l₂. refl",
    ),
    ("length-nil", "length [] ≡ zero", "refl"),
    (
        "length-cons",
        "(a : A) (l : List A) → length (a ∷ l) ≡ suc (length l)",
        "λ a l. refl",
    ),
]

taken, left, inside = [], [], False
for i, line in enumerate(lines):
    if line and not line.startswith(" ") and not line.startswith("--"):
        inside = line == BLOCK
    m = re.match(
        r"^  ((?:unfoldable |abbrev )*)(pub )?([^\s-][^\s]*)( \{[^}]*\})? : ", line
    )
    if not m or not inside:
        continue
    text = [line[2 + len(m.group(1)) + len(m.group(2) or "") :]]
    k = i + 1
    while k < len(lines) and lines[k].startswith("      "):
        text.append(lines[k][2:])
        k += 1
    name = m.group(3)
    if not m.group(2) or name in NOT_LEMMAS:
        continue
    joined = " ".join(text)
    binders = {v for b in re.findall(r"[({]([^(){}:]+) : ", joined) for v in b.split()}
    words = re.sub(r"[(){}]", r" \g<0> ", joined).split()[2:]
    foreign = [w for w in words if w not in VOCABULARY and w not in binders]
    # (a definition into List A or ℕ is no statement: a statement ends in a type that the vocabulary's relations make)
    stated = any(
        w in words for w in "≡ ≢ ≤ < ⊥ ¬ ↔ Path IsPrefix IsSuffix IsInfix".split()
    )
    (left if foreign or m.group(4) or not stated else taken).append((name, text))
names = [n for n, _ in taken]
assert len(names) == len(set(names)), "a name is taken twice"
assert not set(names) & {n for n, _, _ in CLAUSES}, (
    "a clause has a lemma's name: " + " ".join(set(names) & {n for n, _, _ in CLAUSES})
)
made_explicit = [n for n in names if n in EXPLICIT]
assert len(made_explicit) == len(EXPLICIT), (
    "EXPLICIT names lemmas that are not carried: "
    + " ".join(set(EXPLICIT) - set(made_explicit))
)


def read_as(text, texts, length):
    """The signature with "List A" as texts, "A" as Char and "length" as length: whole words only."""
    out = []
    for l in text:
        l = re.sub(r"\(List A\)", texts, l)
        l = re.sub(r"(?<![^\s(){}])List A(?![^\s(){}])", texts, l)
        l = re.sub(r"(?<![^\s(){}])A(?![^\s(){}])", "Char", l)
        l = re.sub(r"(?<![^\s(){}])length(?![^\s(){}])", length, l)
        out.append(l)
    return out


LAWS = """-- What `TextLemmas` carries from std's `List Char` to the texts of the `string` extension: STATEMENTS, read
-- over the operations of any structure T of `TextStr`'s kind. No proof stands here. First the clauses of std's
-- definitions, which hold there by computation and have no lemma; then the lemmas of `std.List` that this vocabulary
-- can state, each under its own name and in its own words, with `List A` read as `Text` and `A` as `Char`.
-- WRITTEN BY A PROGRAM, all of it, from the signatures of lib/src/List.antt: tools/carry-text/carry_text.py.
from Prim.Native.Char use Char
from std.Path use ◌≡◌, Path
from std.Logic use ◌≢◌, ◌↔◌
from text.TextStr use TextType

mod _ (T : TextType) where
  abbrev pub ℕ : Type 0
  ℕ = T.0.0

  abbrev pub Text : Type 0
  Text = T.1

  open T.0.1 use zero, suc, ◌+◌, ◌-◌, ◌≤◌

  infix 50 ◌<◌
  abbrev pub ◌<◌ : ℕ → ℕ → Type 0
  n < m = suc n ≤ m

  abbrev pub [] : Text
  [] = T.2.nil

  infixr 67 ◌∷◌
  abbrev pub ◌∷◌ : Char → Text → Text
  c ∷ s = T.2.cons c s

  infixl 65 ◌++◌
  abbrev pub ◌++◌ : Text → Text → Text
  s ++ t = T.2.append s t

  abbrev pub length : Text → ℕ
  length s = T.2.length s

  abbrev pub one : ℕ
  one = suc zero

  -- std's three relations, in its words
  abbrev pub IsPrefix : Text → Text → Type 0
  IsPrefix l₁ l₂ = (t : Text) × Path Text (l₁ ++ t) l₂

  abbrev pub IsSuffix : Text → Text → Type 0
  IsSuffix l₁ l₂ = (t : Text) × Path Text (t ++ l₁) l₂

  abbrev pub IsInfix : Text → Text → Type 0
  IsInfix l₁ l₂ = ∥ ((s : Text) × (t : Text) × Path Text (s ++ l₁ ++ t) l₂) ∥₁

