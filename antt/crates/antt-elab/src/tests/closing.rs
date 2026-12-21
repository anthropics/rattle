// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw L`, `rw⁻¹ L` and `simp L` with no last term: what is left is closed by reflexivity (spec §4.13).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{BASE}{src}");
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (status, _, said) = verdict(c, n);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
    }
}

const BASE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

"#;

/// With no last term the three close what they leave, where its two sides convert. The term is that of the same call with `refl`.
#[test]
fn what_is_left_holds_by_reflexivity() {
    let src = r#"by-rw : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-rw f k = rw +-zero

by-rw-with-refl : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-rw-with-refl f k = rw +-zero refl

by-a-list : (f : ℕ → ℕ) (k m : ℕ) → k ≡ m → f (k + zero) ≡ f m
by-a-list f k m e = rw (+-zero, e)

the-other-way : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
the-other-way f k = rw⁻¹ (← +-zero)

by-simp : (f : ℕ → ℕ) (k : ℕ) → f (k + zero + zero) ≡ f k
by-simp f k = simp +-zero

-- what is left computes
computes : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f (zero + k)
computes f k = rw +-zero

-- among other arguments the call stands in parentheses
among : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (k : ℕ) → k + zero + zero ≡ k
among tr k = tr (k + zero + zero) (k + zero) k (rw +-zero) (simp +-zero)
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "by-rw",
                "by-rw-with-refl",
                "by-a-list",
                "the-other-way",
                "by-simp",
                "computes",
                "among",
            ],
        );
    });
}

/// What is left does not hold so: the refusal shows it.
#[test]
fn what_is_left_is_shown() {
    let src = r#"two-sides : (f : ℕ → ℕ) (k m : ℕ) → f (k + zero) ≡ f m
two-sides f k m = rw +-zero
