// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operator with its module before its first part, `a X.* b` (spec §2.4).

use super::modules::run_as;
use crate::session::Status;

const X: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data B : Type 0 where
  tt : B
  ff : B

pub data L : Type 0 where
  infixr 5 ◌∷◌
  [] : L
  ◌∷◌ : ℕ → L → L

pub data C : Type 0 where
  infix 3 pr◌on◌
  pr◌on◌ : ℕ → ℕ → C

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

infixl 7 ◌*◌
abbrev pub ◌*◌ : ℕ → ℕ → ℕ
zero * m = zero
suc n * m = m + n * m

infix 1 if◌then◌else◌ if◌then◌
abbrev pub if◌then◌else◌ : {A : Type 0} → B → A → A → A
if tt then x else y = x
if ff then x else y = y

abbrev pub if◌then◌ : B → ℕ → ℕ
if tt then x = x
if ff then x = zero

abbrev pub ⟦◌⟧ : ℕ → ℕ
⟦ n ⟧ = suc n

infixl 9 ◌!
abbrev pub ◌! : ℕ → ℕ
n ! = suc n

infixr 5 ◌++◌
abbrev pub ◌++◌ : L → L → L
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

abbrev pub ◌&◌ : ℕ → ℕ → ℕ
◌&◌ a b = a

infixl 4 ◌both◌
abbrev pub ◌both◌ : ℕ → ℕ → ℕ
a both b = a

abbrev pub both : ℕ
both = zero

infixl 4 ◌%◌
abbrev ◌%◌ : ℕ → ℕ → ℕ
a % b = a
";

const FILES: [(&str, &str); 4] = [
    ("lib", "pub mod X\npub mod Ap\npub mod Re\npub mod Use\n"),
    ("lib.X", X),
    (
        "lib.Ap",
        "mod Ap (k : ℕ) where\nfrom lib.X use ℕ\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = k\n",
    ),
    (
        "lib.Re",
        "from lib.X use zero\npub from lib.X use ◌*◌ as ◌⊗◌\npub use lib.X\npub from lib.Ap zero use ◌⊕◌\n",
    ),
];

const HEADER: &str = "use lib.X\nfrom lib.X use ℕ, B, L, zero, suc, tt\nuse lib.Re as R\n\n";

#[test]
fn it_is_read_by_the_fixity_of_its_row_in_terms_and_patterns() {
    let text = "\
a : (x y z : ℕ) → Path ℕ (x X.+ y X.* z) (X.◌+◌ x (X.◌*◌ y z))
a x y z = λ i. x X.+ y X.* z

b : (c : B) (then : ℕ) → Path ℕ (X.if c then (then) else zero) (X.if◌then◌else◌ c then zero)
b c then = λ i. X.if c then (then) else zero

c : (t : B) → Path ℕ (X.if t then zero) (X.if◌then◌ t zero)
c t = λ i. X.if t then zero

