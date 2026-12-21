// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank is solved to does not turn on the order of definitions that do not rest on each other.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

data Box (A : Type 0) (n : A) : Type 0 where
  box : Box A n

data BoxT (A : Type 0) : Type 0 where
  box_t : BoxT A

";

/// Each definition's name, the one that it names, and its text.
const DEFINITIONS: &[(&str, &str, &str)] = &[
    (
        "g",
        "",
        "abbrev g : ℕ → ℕ → ℕ\ng a zero = a\ng a (suc k) = k\n",
    ),
    ("g2", "g", "abbrev g2 : ℕ → ℕ → ℕ\ng2 a q = g a q\n"),
    ("h", "", "abbrev h : ℕ → ℕ\nh zero = zero\nh (suc k) = k\n"),
    ("idf", "", "abbrev idf : ℕ → ℕ\nidf x = x\n"),
    ("k", "", "abbrev k : ℕ → ℕ\nk x = x\n"),
    ("two", "", "abbrev two : ℕ → ℕ → ℕ × ℕ\ntwo a b = (a, b)\n"),
    (
        "mk",
        "g",
        "abbrev mk : ℕ → ℕ → ℕ × ℕ\nmk a q = (g a q, a)\n",
    ),
    (
        "gr",
        "",
        "abbrev gr : ℕ → ℕ → ℕ × ℕ\ngr a zero = (a, a)\ngr a (suc k) = (k, a)\n",
    ),
    ("idr", "", "abbrev idr : ℕ × ℕ → ℕ × ℕ\nidr x = x\n"),
    (
        "Fam",
        "",
        "abbrev Fam : ℕ → ℕ → Type 0\nFam a zero = Box ℕ a\nFam a (suc k) = ℕ\n",
    ),
    ("IdT", "", "abbrev IdT : Type 0 → Type 0\nIdT A = A\n"),
];

/// What is tried, the definitions that are put in every order, and the text below them.
const SHAPES: &[(&str, &[&str], &str)] = &[
    ("a wrapper", &["g", "idf"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("the two meet at one head on the way", &["g", "idf", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (idf m)) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (idf (g a q)) → P (idf (g b q)) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("eliminators pile up on the other side", &["g", "g2", "h", "idf"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (h (g2 a q))) → P (h (h (g2 b q))) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("two fields of one call", &["g", "two", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k ((two m zero).0)) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ ((two zero (g a q)).1) → P ((two zero (g b q)).1) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("both unfold, and the other side is stuck", &["g", "h", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (h (suc m))) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (g a q)) → P (h (g b q)) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("at a record type", &["g", "mk", "idr"], "\
via : (P : ℕ × ℕ → Type 0) (m : ℕ × ℕ) → Box (ℕ × ℕ) (idr m) → P m → ℕ
via P m x p = zero

w : (P : ℕ × ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box (ℕ × ℕ) (mk a q) → P (mk b q) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("types", &["IdT", "Fam"], "\
via : (P : Type 0 → Type 0) (M : Type 0) → BoxT (IdT M) → P M → ℕ
via P M x p = zero

w : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → BoxT (Fam a q) → P (Fam b q) → ℕ
w P a b q e x p = via P _ x (rw e p)

via2 : (P : Type 0 → Type 0) (M : Type 0) → IdT M → P M → ℕ
via2 P M x p = zero

w2 : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → Fam a q → P (Fam b q) → ℕ
w2 P a b q e x p = via2 P _ x (rw e p)
"),
    ("both come to blanks", &["g", "idf", "k"], "\
via : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ k n → Box ℕ n → P m → ℕ
