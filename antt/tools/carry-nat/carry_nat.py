








































                "      " + n + " = " + p + ";" for n, _, p in CLAUSES
                "    " + l for _, text in taken for l in ["pub " + text[0]] + text[1:]
                + ["M." + n for n in everywhere if "abbrev" not in marks[n]]
                [n + "'" for n in everywhere[-1:]]
                groups.append([shown, [v], m.group(3)])
                groups[-1][1].append(v)
            "%s: EXPLICIT names %s, but no binder group for it stands at the start of the signature's first line"
            "CLAUSE-EXPORTS": "\n\n".join(export(n, t) for n, t in clauses),
            "CLAUSE-FIELDS": "\n".join("    pub " + t[0] for _, t in clauses),
            "CLAUSE-PROOFS": "\n".join(
            "EXPLICIT-COUNT": str(len(made_explicit)),
            "EXPLICIT-NAMES": wrapped(made_explicit),
            "EXPORTS": "\n\n".join(export(n, t) for n, t in taken),
            "FIELDS": "\n".join(
            "LAWS-UNFOLDING": unfolding(
            "PROOFS": "\n".join("      " + n + " = M." + n + ";" for n, _ in taken),
            # (std's own numerals too, where std.Nat does not mark them `abbrev`)
            % (name, " ".join(want))
            ),
            ),
            ).rstrip("\n"),
            else:
            if groups and groups[-1][0] == shown and groups[-1][2] == m.group(3):
            left.append(v if shown else "{" + v + "}")
            line = "--"
            out.append(line)
            right.append(" " + v if m.group(1) == "(" else " {" + v + " = " + v + "}")
            shown = m.group(1) == "(" or v in want
            want = [w for w in want if w != v]
        " " + " ".join(left),
        " ".join(n for n, _ in left),
        "".join(right),
        "not what tools/carry-nat/carry_nat.py writes (run it, do not edit them by hand): "
        "pub "
        ("(%s : %s)" if s else "{%s : %s}") % (" ".join(vs), ty) for s, vs, ty in groups
        )
        + " ".join(stale)
        + " = native_laws."
        + "\n"
        + "\n".join(text)
        + left
        + line
        + name
        + name
        + right
        : max((i + 1 for i, n in enumerate(NUMERALS) if n in words), default=0)
        [head + binders + (" → " if arrow else " ") + rest] + text[1:],
        arrow = m.group(4)
        assert m, (
        continue
        continue
        for v in m.group(2).split():
        if len(line) + len(word) > width:
        k += 1
        LAWS,
        len(CLAUSES),
        len(left),
        len(made_explicit),
        len(taken),
        line += word
        m = re.match(r"([({])([^(){}:]+) : ([^(){}]+)[)}] (→ )?", rest)
        NAT,
        r"^((?:unfoldable |abbrev )*)(pub )?([^\s-][^\s]*)( \{[^}]*\})? : ", line
        re.sub(r"[(){}]", " ", " ".join(l for text in texts for l in text)).split()
        rest = rest[m.end() :]
        stale.append(path)
        template = template.replace("@" + key + "@", value)
        text, left, right = explicit(name, text)
        text.append(lines[k])
        word = " `" + n + "`" + ("," if i + 1 < len(names) else "")
        write(path, text)
        {
        {
        },
        },
      add_hom = from_hom₂ M.◌+◌ ◌+◌ to_ℕ-+;
      div_hom = from_ℕ-/;
      le_hom = le≃;
      max_hom = from_hom₂ M.max max to_ℕ-max;
      min_hom = from_hom₂ M.min min to_ℕ-min;
      mod_hom = from_ℕ-%;
      mul_hom = from_hom₂ M.◌*◌ ◌*◌ to_ℕ-*;
      pow_hom = from_hom₂ M.◌^◌ ◌^◌ to_ℕ-^;
      pred_hom = from_hom₁ M.pred pred to_ℕ-pred;
      sub_hom = from_hom₂ M.◌-◌ ◌-◌ to_ℕ--;
      suc_hom = λ x. refl;
      zero_hom = refl;
    """The names with commas, broken into comment lines; the first line continues the template's."""
    """The numerals up to the greatest that one of the signatures mentions: `two` is `suc one`."""
    """The signature with the arguments of EXPLICIT[name] explicit, each in its place, and the clause that hands them on."""
    "carried %d (%d with arguments made explicit) and %d clauses; left %d: %s"
    "div-mul_cancel": "n",
    "dvd-add": "a",
    "dvd-add_iff_left": "k",
    "dvd-add_iff_right": "k",
    "dvd-mod_iff": "k",
    "dvd-mul_left_of_dvd": "a",
    "dvd-mul_right_of_dvd": "a",
    "dvd-sub": "k",
    "dvd-sub_iff_left": "m",
    "dvd-sub_iff_right": "m",
    "dvd_iff_mod-eq-zero": "m",
    "dvd_of_mod-eq-zero": "m",
    "dvd_of_mul-dvd-mul_left": "m",
    "dvd_of_mul-dvd-mul_right": "m",
    "dvd_trans": "a",
    "emod_pos_of_not-dvd": "a",
    "EXPLICIT names lemmas that are not carried: "
    "Laws.antt": fill(
    "mod-eq-zero_of_dvd": "m",
    "mod-mod_of_dvd": "c",
    "mul-div_assoc": "k",
    "mul-div_cancel'": "n",
    "mul-dvd-mul": "a c",
    "mul-dvd-mul_left": "b",
    "mul-dvd-mul_right": "a",
    "Nat.antt": fill(
    "one two three ◌+◌ mul_f ◌*◌ pred ◌-◌ ◌^◌ min max ◌%◌ ◌/◌ ◌<◌ ◌∣◌ Fin".split()
    "ℕ zero suc pred one two three + * - / % ^ min max ≤ < ∣ ≡ ≢ ¬ ⊎ × ↔ ∨₁ IsProp IsSet → : ( ) { }".split()
    % (
    ("add-suc", "(n m : ℕ) → n + suc m ≡ suc (n + m)", "λ n m. refl"),
    ("add-zero", "(n : ℕ) → n + zero ≡ n", "λ n. refl"),
    ("mul-suc", "(n m : ℕ) → n * suc m ≡ n * m + n", "λ n m. refl"),
    ("mul-zero", "(n : ℕ) → n * zero ≡ zero", "λ n. refl"),
    ("pow-suc", "(n m : ℕ) → n ^ suc m ≡ n ^ m * n", "λ n m. refl"),
    ("pow-zero", "(n : ℕ) → n ^ zero ≡ one", "λ n. refl"),
    ("sub-suc", "(n m : ℕ) → n - suc m ≡ pred (n - m)", "λ n m. refl"),
    ("sub-zero", "(n : ℕ) → n - zero ≡ n", "λ n. refl"),
    ("suc-max-suc", "(n m : ℕ) → max (suc n) (suc m) ≡ suc (max n m)", "λ n m. refl"),
    ("zero-max", "(m : ℕ) → max zero m ≡ m", "λ m. refl"),
    ("zero-min", "(m : ℕ) → min zero m ≡ zero", "λ m. refl"),
    (left if foreign or m.group(4) else taken).append((name, text))
    )
    )
    )
    )
    )
    )
    )
    ),
    ),
    + " ".join(set(EXPLICIT) - set(made_explicit))
    -- std's clauses
    -- std's lemmas
    ]
    binders = " ".join(
    binders = {v for b in re.findall(r"[({]([^(){}:]+) : ", joined) for v in b.split()}
    elif not same_words(open(path, encoding="utf-8").read(), text):
    for i, n in enumerate(names):
    for key, value in parts.items():
    foreign = [w for w in words if w not in VOCABULARY and w not in binders]
    from ..antt_lines import same_words, unbroken, write
    from antt_lines import same_words, unbroken, write
    groups, left, right = [], [], []
    head, rest = text[0][: len(name) + 3], text[0][len(name) + 3 :]
    if name in EXPLICIT:
    if not check:
    if not m.group(2) or name in NOT_LEMMAS or name in BY_HAND:
    if not m:
    joined = " ".join(text)
    k = i + 1
    left = right = ""
    line = unfolding([n + "'" for n in numerals([text])[-1:]])
    m = re.match(
    marks[name] = m.group(1)
    max = M.max;
    max = max;
    min = M.min;
    min = min;
    name = m.group(3)
    out, line = [], "-- They are:"
    out.append(line)
    path = root + "/lib/native/src/" + name
    pred = M.pred;
    pred = pred;
    record {
    record {
    return "\n".join(out)[len("-- They are: ") :]
    return "unfolding " + " ".join(names) + "\n" if names else ""
    return (
    return (
    return NUMERALS[
    return template
    suc = M.suc;
    suc = suc;
    sys.exit(
    text = [line[len(m.group(1)) + len(m.group(2) or "") :]]
    want = EXPLICIT[name].split()
    while k < len(lines) and lines[k].startswith("    "):
    while want:
    words = re.sub(r"[(){}]", r" \g<0> ", joined).split()[2:]
    words = set(
    zero = M.zero;
    zero = zero;
    }
    }
    ℕ, zero, suc, one, two, three, pred, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, min, max, ◌≤◌, ◌<◌, ◌∣◌
    ℕ≃, to_ℕ-pred, to_ℕ-+, to_ℕ-*, to_ℕ--, to_ℕ-^, to_ℕ-min, to_ℕ-max, from_hom₁, from_hom₂, le≃
    ◌%◌ = M.◌%◌;
    ◌%◌ = ◌%◌;
    ◌*◌ = M.◌*◌;
    ◌*◌ = ◌*◌;
    ◌+◌ = M.◌+◌;
    ◌+◌ = ◌+◌;
    ◌-◌ = M.◌-◌;
    ◌-◌ = ◌-◌;
    ◌/◌ = M.◌/◌;
    ◌/◌ = ◌/◌;
    ◌^◌ = M.◌^◌;
    ◌^◌ = ◌^◌;
    ◌≤◌ = M.◌≤◌;
    ◌≤◌ = ◌≤◌;
  a ∣ b = ∥ ((c : ℕ) × (b ≡ a * c)) ∥₁
  abbrev pub str : NatStr ℕ
  abbrev pub ℕ : Type 0
  abbrev pub ◌<◌ : ℕ → ℕ → Type 0
  abbrev pub ◌∣◌ : ℕ → ℕ → Type 0
  infix 50 ◌<◌ ◌∣◌
  M.ℕ,
  n < m = suc n ≤ m
  one = suc zero
  open str use zero, suc, pred, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, min, max, ◌≤◌
  pub record CoreNatLaws : Type 0 where
  record {
  record {
  str = N.1
  three = suc two
  two = suc one
  unfoldable pub one : ℕ
  unfoldable pub three : ℕ
  unfoldable pub two : ℕ
  unfolding one
  unfolding two
  },
  },
  ℕ = N.0
  ℕ,
"""
"""
"""
"""Writes lib/native/src/Laws.antt and Nat.antt, whole, from the SIGNATURES of lib/src/Nat.antt.
# (the native min and max have std's clauses): they are here so that each operation's clauses are all to be had by name.
# arguments the refusal names: each stands only under a native *, / or % (a ∣ b unfolds to a path to a * c), which is
# Bridge.antt proves it: the equivalence of the two orders needs it
# Copyright 2026 Anthropic PBC
# declaration of Nat.antt whose type mentions some names the greatest of them on its `unfolding` line. That is enough:
# definitions, not statements: each has its native counterpart (README.md)
# in Laws.antt each numeral's own line names the one below it.
# Lemmas whose std signature does not determine an argument over the native operations, with the implicit
# mul-suc and sub-suc do NOT hold by computation and need these lemmas. The others hold by computation on both sides
# Nat.add_succ, …). The native +, * and - recurse otherwise, so over the native numbers add-zero, add-suc, mul-zero,
# one, two and three are definitions on all three sides. The extension's are `abbrev`. Those of Laws.antt are not, so a
# opaque, and antt does not infer an implicit from under a call that cannot compute. The export takes
# SPDX-License-Identifier: Apache-2.0
# std's own clauses, which hold there by computation and so have no lemma in std.Nat (Lean's names: Nat.add_zero,
# them explicitly, in their places; at a use `_` fills them in. One missing here makes the check of lib/native fail.
# what the structure NatStr, the section of Laws.antt and the imports give a meaning to
#!/usr/bin/env python3
)
)
)
)
)
)
--
--
--
-- (`Examples`). To RUN one does go through unary numbers. That happens when the value of a `subst` along it is asked
-- alone, and a proof is not run when it is applied, nor when it sits in a pair or under a constructor
-- and a homomorphism (`Bridge`, `DivMod`), so by the structure identity principle (std's `Sip`) the two
-- and the one step that carries them
-- Checked under `--allow-native-ext nat`. WRITTEN BY A PROGRAM, all of it, from the signatures of
-- different proofs of one fact: at large numerals use `le_prop` there.
-- for by `refl`, in a family that computes on the number: for `add_comm` that took four times the steps of std's own
-- hold there by computation and have no lemma; then the lemmas of `std.Nat` that this vocabulary can state, each
-- In @EXPLICIT-COUNT@ lemmas an argument that std makes implicit is explicit (two in `mul-dvd-mul`), because antt cannot infer it over
-- lib/src/Nat.antt: tools/carry-nat/carry_nat.py. Change the program, not this file.
-- of what arrives.
-- order is a point of `Str`'s `NatType`, the native numbers with theirs are another, `from_ℕ` is an equivalence
-- points are EQUAL, and ONE `subst` along that path carries the record of all the lemmas. Each lemma below is a projection
-- proof at std's ℕ, which grow with the square of the numbers. It also happens when conversion has to compare two
-- so they are equal
-- std's lemmas, by name
-- std's own name and with std's own statement. None is proved again. std's ℕ with its operations and its
-- structure N of `Str`'s kind instead of ℕ's. No proof stands here. First the clauses of std's definitions, which
-- the native operations (the program's `EXPLICIT` says why). At a use write `_` for it, as in `dvd_trans _ h k`.
-- the two points
-- They are: @EXPLICIT-NAMES@.
-- To USE a lemma here, at numerals of any size, translates nothing: its statement speaks of the native operations
-- under its own name and in its own words. (`zero-le` and `suc-le-suc` are not among them: they are the order's constructors.)
-- WRITTEN BY A PROGRAM, all of it, from the signatures of lib/src/Nat.antt: tools/carry-nat/carry_nat.py.
@CLAUSE-EXPORTS@
@CLAUSE-FIELDS@
@CLAUSE-PROOFS@
@EXPORTS@
@FIELDS@
@LAWS-UNFOLDING@
@PROOFS@
]
A `pub` signature is taken when it has no universe level of its own, its name is not in NOT_LEMMAS or BY_HAND, and every
abbrev pub Mathlibℕ : NatType
abbrev pub Nativeℕ : NatType
args = [a for a in args if a != "--check"]
args = sys.argv[1:]
assert len(made_explicit) == len(EXPLICIT), (
BY_HAND = {"le_prop"}
check = "--check" in args
CLAUSES = [
clauses = [(n, [n + " : " + t]) for n, t, _ in CLAUSES]
def explicit(name, text):
def export(name, text):
def fill(template, parts):
def numerals(texts):
def unfolding(names):
def wrapped(names, width=118):
everywhere = numerals([t for _, t in clauses + taken])
except ImportError:  # run by its path
EXPLICIT = {
for i, line in enumerate(lines):
for name, text in written.items():
from native.Bridge use
from native.DivMod use from_ℕ-/, from_ℕ-%
from native.Laws use CoreNatLaws
from native.Laws use one as one', two as two', three as three'
from native.Str use NatStr, NatType
from native.Str use NatStrEquiv
from native.Str use NatType, IsNatHom, nat_univalent
from Prim.Native.Nat use
from std.Logic use ◌≢◌, ◌⊎◌, ◌↔◌, ◌∨₁◌
from std.Logic use ◌≢◌, ◌⊎◌, ◌↔◌, ◌∨₁◌
from std.Path use ◌≡◌
from std.Path use ◌≡◌, refl, subst
from std.Sip use sip
from_ℕ_hom =
if stale:
import os
import re
import sys
LAWS = """-- What `native.Nat` carries from std's ℕ to the native numbers: STATEMENTS, read over the operations of any
lines = unbroken(open(root + "/lib/src/Nat.antt", encoding="utf-8").read()).split("\n")
made_explicit = [n for n, _ in taken if n in EXPLICIT]
mathlib_laws =
Mathlibℕ = (
Mathlibℕ≡Nativeℕ = sip nat_univalent Mathlibℕ Nativeℕ (ℕ≃, from_ℕ_hom)
mod _ (N : NatType) where
NAT = """-- std's lemmas about ℕ (`std.Nat`), for the native numbers of the `nat` extension, each under
native_laws = subst CoreNatLaws Mathlibℕ≡Nativeℕ mathlib_laws
Nativeℕ = (
NOT_LEMMAS = set(
NUMERALS = ["one", "two", "three"]
print(
pub from_ℕ_hom : IsNatHom Mathlibℕ Nativeℕ ℕ≃
pub mathlib_laws : CoreNatLaws Mathlibℕ
pub Mathlibℕ≡Nativeℕ : Mathlibℕ ≡ Nativeℕ
pub native_laws : CoreNatLaws Nativeℕ
record CoreNatLaws, and into the export with only the binders that EXPLICIT names made explicit; no proof is read or copied.
root = args[0] if args else "."
Run `antt fmt` on what it writes. With --check it writes nothing, and exits 1 if either file has other words than it would write.
Run from the antt folder: python3 tools/carry-nat/carry_nat.py [--check] [ANTT-DIR]. See README.md beside this file.
stale = []
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
taken, left, marks = [], [], {}
try:
unfolding NatStrEquiv
unfolding ℕ≃
use std.Nat as M
VOCABULARY = set(
word of it is a binder of its own or stands in VOCABULARY. Its text after the marks goes, unchanged, into a field of the
written = {
}
}
