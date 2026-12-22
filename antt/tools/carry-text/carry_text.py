








































                    read_as(text, "Text", "length")
                "      " + n + " = " + p + ";" for n, _, p in CLAUSES
                "    " + l
                "    pub " + read_as(t, "Text", "length")[0] for _, t in clauses
                )
                for _, text in taken
                for l in (lambda t: ["pub " + t[0]] + t[1:])(
                groups.append([shown, [v], m.group(3)])
                groups[-1][1].append(v)
            "%s: EXPLICIT names %s, but no binder group for it stands at the start of the signature's first line"
            "CLAUSE-EXPORTS": "\n\n".join(export(n, t) for n, t in clauses),
            "CLAUSE-FIELDS": "\n".join(
            "CLAUSE-PROOFS": "\n".join(
            "EXPLICIT-COUNT": str(len(made_explicit)),
            "EXPLICIT-NAMES": ", ".join("`" + n + "`" for n in made_explicit),
            "EXPORTS": "\n\n".join(export(n, t) for n, t in taken),
            "FIELDS": "\n".join(
            "PROOFS": "\n".join("      " + n + " = L." + n + ";" for n, _ in taken),
            % (name, " ".join(want))
            ),
            ),
            ),
            else:
            if groups and groups[-1][0] == shown and groups[-1][2] == m.group(3):
            left_.append(v if shown else "{" + v + "}")
            right.append(" " + v if m.group(1) == "(" else " {" + v + " = " + v + "}")
            shown = m.group(1) == "(" or v in want
            want = [w for w in want if w != v]
        " " + " ".join(left_),
        "".join(right),
        "(a : A) (l : List A) → length (a ∷ l) ≡ suc (length l)",
        "(a : A) (l₁ l₂ : List A) → (a ∷ l₁) ++ l₂ ≡ a ∷ (l₁ ++ l₂)",
        "cons-append",
        "length-cons",
        "not what tools/carry-text/carry_text.py writes (run it, do not edit them by hand): "
        "pub "
        "λ a l. refl",
        "λ a l₁ l₂. refl",
        ("(%s : %s)" if s else "{%s : %s}") % (" ".join(vs), ty) for s, vs, ty in groups
        )
        + " ".join(stale)
        + " = native_laws."
        + "\n"
        + "\n".join(text)
        + left_
        + name
        + name
        + right
        [head + binders + (" → " if arrow else " ") + rest] + text[1:],
        arrow = m.group(4)
        assert m, (
        continue
        continue
        for v in m.group(2).split():
        inside = line == BLOCK
        k += 1
        l = re.sub(r"(?<![^\s(){}])A(?![^\s(){}])", "Char", l)
        l = re.sub(r"(?<![^\s(){}])length(?![^\s(){}])", length, l)
        l = re.sub(r"(?<![^\s(){}])List A(?![^\s(){}])", texts, l)
        l = re.sub(r"\(List A\)", texts, l)
        LAWS,
        LEMMAS,
        m = re.match(r"([({])([^(){}:]+) : ([^(){}]+)[)}] (→ )?", rest)
        out.append(l)
        r"^  ((?:unfoldable |abbrev )*)(pub )?([^\s-][^\s]*)( \{[^}]*\})? : ", line
        rest = rest[m.end() :]
        stale.append(path)
        template = template.replace("@" + key + "@", value)
        text, left_, right = explicit(name, text)
        text.append(lines[k][2:])
        turned(open(root + "/lib/src/" + f + ".antt", encoding="utf-8").read())
        w in words for w in "≡ ≢ ≤ < ⊥ ¬ ↔ Path IsPrefix IsSuffix IsInfix".split()
        write(path, text)
        {
        {
        },
        },
    """The signature with "List A" as texts, "A" as Char and "length" as length: whole words only."""
    """The signature with the arguments of EXPLICIT[name] explicit, each in its place, and the clause that hands them on."""
    "a clause has a lemma's name: " + " ".join(set(names) & {n for n, _, _ in CLAUSES})
    "carried %d (%d with arguments made explicit) and %d clauses; left %d in the blocks that were read"
    "EXPLICIT names lemmas that are not carried: "
    "infix-cons": "l₁",
    "IsSuffix-length-le": "l₁",
    "IsSuffix-trans": "l₁",
    "List A [] ∷ ++ length IsPrefix IsSuffix IsInfix ℕ zero suc one + - ≤ < ≡ ≢ ¬ ⊥ ⊎ × ↔ Path → : ( ) { }".split()
    "ne-nil_of_length-eq-add-one": "n",
    "TextLaws.antt": fill(
    "TextLemmas.antt": fill(
    # (a definition into List A or ℕ is no statement: a statement ends in a type that the vocabulary's relations make)
    % (len(taken), len(made_explicit), len(CLAUSES), len(left))
    (
    (
    ("length-nil", "length [] ≡ zero", "refl"),
    ("nil-append", "(l : List A) → [] ++ l ≡ l", "λ l. refl"),
    (left if foreign or m.group(4) or not stated else taken).append((name, text))
    )
    )
    )
    )
    )
    )
    ),
    ),
    ),
    ),
    ).split("\n")
    + " ".join(set(EXPLICIT) - set(made_explicit))
    -- std's clauses
    -- std's lemmas
    binders = " ".join(
    binders = {v for b in re.findall(r"[({]([^(){}:]+) : ", joined) for v in b.split()}
    chained(line)
    elif not same_words(open(path, encoding="utf-8").read(), text):
    for f in ("List/Basic", "List")
    for key, value in parts.items():
    for l in text:
    for line in unbroken(
    foreign = [w for w in words if w not in VOCABULARY and w not in binders]
    from ..antt_lines import chained, same_words, turned, unbroken, write
    from antt_lines import chained, same_words, turned, unbroken, write
    groups, left_, right = [], [], []
    head, rest = text[0][: len(name) + 3], text[0][len(name) + 3 :]
    if line and not line.startswith(" ") and not line.startswith("--"):
    if name in EXPLICIT:
    if not check:
    if not m or not inside:
    if not m.group(2) or name in NOT_LEMMAS:
    joined = " ".join(text)
    k = i + 1
    left_ = right = ""
    m = re.match(
    name = m.group(3)
    out = []
    path = root + "/lib/native-text/src/" + name
    print(" ".join(names))
    record {
    return (
    return (
    return out
    return template
    stated = any(
    sys.exit(
    text = [line[2 + len(m.group(1)) + len(m.group(2) or "") :]]
    text = read_as(text, "String", "count")
    want = EXPLICIT[name].split()
    while k < len(lines) and lines[k].startswith("      "):
    while want:
    words = re.sub(r"[(){}]", r" \g<0> ", joined).split()[2:]
    }
  -- std's three relations, in its words
  [] = T.2.nil
  abbrev pub [] : Text
  abbrev pub IsInfix : Text → Text → Type 0
  abbrev pub IsPrefix : Text → Text → Type 0
  abbrev pub IsSuffix : Text → Text → Type 0
  abbrev pub length : Text → ℕ
  abbrev pub one : ℕ
  abbrev pub Text : Type 0
  abbrev pub ℕ : Type 0
  abbrev pub ◌++◌ : Text → Text → Text
  abbrev pub ◌<◌ : ℕ → ℕ → Type 0
  abbrev pub ◌∷◌ : Char → Text → Text
  c ∷ s = T.2.cons c s
  infix 50 ◌<◌
  infixl 65 ◌++◌
  infixr 67 ◌∷◌
  IsInfix l₁ l₂ = ∥ ((s : Text) × (t : Text) × Path Text (s ++ l₁ ++ t) l₂) ∥₁
  IsPrefix l₁ l₂ = (t : Text) × Path Text (l₁ ++ t) l₂
  IsSuffix l₁ l₂ = (t : Text) × Path Text (t ++ l₁) l₂
  length s = T.2.length s
  n < m = suc n ≤ m
  one = suc zero
  open T.0.1 use zero, suc, ◌+◌, ◌-◌, ◌≤◌
  pub record CoreListLaws : Type 0 where
  s ++ t = T.2.append s t
  Text = T.1
  ℕ = T.0.0
"""
"""
"""
"""Writes lib/native-text/src/TextLaws.antt and TextLemmas.antt, whole, from the SIGNATURES of lib/src/List.antt
# "_" fills them in. One missing here makes the check of lib/native-text fail.
# Copyright 2026 Anthropic PBC
# definitions, not statements. (The three relations have their counterparts in TextLaws.antt and in TextBridge.antt. A
# from under a call that cannot compute. The export takes them explicitly, in their places; at a use
# function into Char, carried, would run through the list.)
# Lemmas whose std signature does not determine an argument over the native operations, with the implicit arguments
# SPDX-License-Identifier: Apache-2.0
# std's defining clauses: they hold there by computation and have no lemma
# that the refusal names: each stands only under a native ++, count or +, which is sealed, and antt does not infer an implicit
# what the structure TextStr, the numbers' NatStr, the section of TextLaws.antt and the imports give a meaning to
#!/usr/bin/env python3
)
)
)
)
--
--
--
-- `_` for it, or the text itself. They are: @EXPLICIT-NAMES@.
-- `TextStr`'s `TextType`, the extension's texts over the native numbers are another, `of_list` and `from_ℕ` are
-- and ONE `subst` along that path carries the record of all the lemmas. Each lemma below is a projection of what arrives.
-- and the numbers are the native ones. None is proved again. std's lists of characters over std's ℕ are a point of
-- and the one step that carries them
-- can state, each under its own name and in its own words, with `List A` read as `Text` and `A` as `Char`.
-- Change the program, not this file.
-- Checked with the extensions `nat`, `char` and `string` on, which this library's project file names.
-- definitions, which hold there by computation and have no lemma; then the lemmas of `std.List` that this vocabulary
-- equivalences that respect the operations (`TextBridge`, `native.Nat`), so the two points are EQUAL (`text_path`),
-- explicit, because antt cannot infer it over the native operations (the program's `EXPLICIT` says why): at a use write
-- is applied. To RUN one goes through the list of characters and the unary numbers (`native.Nat`'s head says when that happens).
-- over the operations of any structure T of `TextStr`'s kind. No proof stands here. First the clauses of std's
-- so they are equal
-- statement with two of them in a row has its brackets written here. And in @EXPLICIT-COUNT@ lemmas an argument that std makes implicit is
-- std's lemmas, by name
-- the two points
-- To USE a lemma here translates nothing: its statement speaks of the native operations alone, and a proof is not run when it
-- Two things differ from std's text. std's `++` associates to the left and the extension's to the right, so a
-- under std's own name and with std's own statement, in which `List A` is `String`, `A` is `Char`, `length` is `count`
-- WRITTEN BY A PROGRAM, all of it, from the signatures of lib/src/List.antt: tools/carry-text/carry_text.py.
-- WRITTEN BY A PROGRAM, all of it, from the signatures of lib/src/List.antt: tools/carry-text/carry_text.py.
@CLAUSE-EXPORTS@
@CLAUSE-FIELDS@
@CLAUSE-PROOFS@
@EXPORTS@
@FIELDS@
@PROOFS@
]
]
A pub signature is taken when it stands in a block "mod _ {ℓ} {A : Type ℓ} where", has no universe level of its own, its
abbrev pub MathlibText : TextType
abbrev pub NativeText : TextType
and of lib/src/List/Basic.antt, whose lemmas that file passes on.
args = [a for a in args if not a.startswith("--")]
args = sys.argv[1:]
assert len(made_explicit) == len(EXPLICIT), (
assert len(names) == len(set(names)), "a name is taken twice"
assert not set(names) & {n for n, _, _ in CLAUSES}, (
BLOCK = "mod _ {ℓ} {A : Type ℓ} where"
check = "--check" in args
CLAUSES = [
clauses = [(n, [n + " : " + t]) for n, t, _ in CLAUSES]
def explicit(name, text):
def export(name, text):
def fill(template, parts):
def read_as(text, texts, length):
except ImportError:  # run by its path
EXPLICIT = {
for i, line in enumerate(lines):
for name, text in written.items():
from native.Bridge use ℕ≃
from native.Nat use Mathlibℕ, Nativeℕ, from_ℕ_hom
from Prim.Native.Char use Char
from Prim.Native.Char use Char
from Prim.Native.Nat use ℕ, zero, suc, one, ◌+◌, ◌-◌, ◌≤◌, ◌<◌
from Prim.Native.String use String, [], ◌∷◌, ◌++◌, count
from std.Logic use ◌≢◌, ◌↔◌
from std.Logic use ◌≢◌, ◌↔◌
from std.Path use ◌≡◌, Path
from std.Path use ◌≡◌, Path, refl, subst
from text.TextBridge use Text≃, of_list-++, of_list-length, IsPrefix, IsSuffix, IsInfix
from text.TextLaws use CoreListLaws
from text.TextStr use TextType
from text.TextStr use TextType, IsTextHom, text_path
if "--names" in sys.argv:
if stale:
import os
import re
import sys
LAWS = """-- What `TextLemmas` carries from std's `List Char` to the texts of the `string` extension: STATEMENTS, read
LEMMAS = """-- std's lemmas about lists (`std.List`), at `List Char`, for the texts of the `string` extension, each
lines = [
made_explicit = [n for n in names if n in EXPLICIT]
mathlib_laws =
MathlibText = (Mathlibℕ, L.List Char, record { nil = L.[]; cons = L.◌∷◌; append = L.◌++◌; length = L.length })
MathlibText≡NativeText = text_path MathlibText NativeText ℕ≃ Text≃ from_ℕ_hom of_list_hom
mod _ (T : TextType) where
name is not in NOT_LEMMAS, every word of it is a binder of its own or stands in VOCABULARY, and it states something (one of
names = [n for n, _ in taken]
native_laws = subst CoreListLaws MathlibText≡NativeText mathlib_laws
NativeText = (Nativeℕ, String, record { nil = []; cons = ◌∷◌; append = ◌++◌; length = count })
NOT_LEMMAS = set("length ◌++◌ IsPrefix IsSuffix IsInfix get_last head get_elem".split())
of_list_hom = record { nil_hom = refl; cons_hom = λ c x. refl; append_hom = of_list-++; length_hom = of_list-length }
print(
pub mathlib_laws : CoreListLaws MathlibText
pub MathlibText≡NativeText : MathlibText ≡ NativeText
pub native_laws : CoreListLaws NativeText
pub of_list_hom : IsTextHom MathlibText NativeText ℕ≃ Text≃
root = args[0] if args else "."
Run `antt fmt` on what it writes. With --check it writes nothing, and exits 1 if either file has other words than it would write. With --names it also prints
Run from the antt folder: python3 tools/carry-text/carry_text.py [--check] [--names] [ANTT-DIR]. See README.md beside this file.
stale = []
String, "A" as Char and "length" as count. No proof is read or copied. It is tools/carry-nat/carry_nat.py's method.
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
taken, left, inside = [], [], False
the names of what it carries.
the record CoreListLaws with "List A" read as the structure's texts and "A" as Char, and into the export with "List A" as
the vocabulary's relations occurs in it). Its text goes into a field of
try:
unfolding ℕ≃ Text≃
use std.List as L
VOCABULARY = set(
written = {
}
}
