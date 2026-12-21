




























                "among",
                "by-a-list",
                "by-rw",
                "by-rw-with-refl",
                "by-simp",
                "computes",
                "the-other-way",
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                && !said.contains("is it given more")
                && !said.contains("this one took"),
                (status, kind),
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
                moves,
                said.contains("move it into the goal through a typed"),
                said.contains(&format!("`{kw}` has no last argument")) && said.contains(left),
            "{said}"
            "{said}"
            "{said}"
            &[
            ("by-simp", "simp", "f k ≡ f m"),
            ("no-path", "rw", "P k"),
            ("two-sides", "rw", "f k ≡ f m"),
            (status, kind),
            (status, kind),
            (Status::Rejected, Some(EK::CannotInfer)),
            (Status::Rejected, Some(EK::CannotInfer)),
            );
            );
            );
            );
            ],
            assert!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            c,
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            said.contains("can only be checked against a known type")
        );
        );
        );
        );
        ] {
        admitted(
        admitted(c, &["at-a-hypothesis", "with-a-term", "simp-at"])
        assert!(
        assert!(said.contains("this one took 2"), "{said}");
        assert_eq!(
        assert_eq!(
        assert_eq!(status, Status::Admitted, "{n}: {said}");
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
        for (n, kw, left) in [
        for (n, moves) in [("at-h", false), ("the-goal", true)] {
        let (status, _, said) = verdict(c, n);
        let (status, kind, said) = verdict(c, "the-list-alone");
        let (status, kind, said) = verdict(c, "with-a-term");
        }
        }
    (
    )
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    for n in names {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    let src = format!("{BASE}{src}");
    let src = r#"at-a-hypothesis : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
    let src = r#"at-h : (W : ℕ → Type 0) (Q : (n : ℕ) → W n → Type 0) (a b : ℕ) (v : W a) → a ≡ b → Q a v → ℕ
    let src = r#"by-rw : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
    let src = r#"the-list-alone : (k : ℕ) → k + zero ≡ k
    let src = r#"two-sides : (f : ℕ → ℕ) (k m : ℕ) → f (k + zero) ≡ f m
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    }
    });
    });
    });
    });
    });
  suc : ℕ → ℕ
  zero : ℕ
"#;
"#;
"#;
"#;
"#;
"#;
#[test]
#[test]
#[test]
#[test]
#[test]
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl
-- among other arguments the call stands in parentheses
-- what is left computes
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `rw L`, `rw⁻¹ L` and `simp L` with no last term: what is left is closed by reflexivity (spec §4.13).
/// (Beside the point of this file.) The refusal of an ill-typed motive advises to move a hypothesis into the goal
/// (status, first error kind, first error message) of declaration `n`.
/// and one that took a last term may have taken what was meant for the text around it.
/// only where it is the goal that is rewritten.
/// The other shapes are read as they were.
/// What is left does not hold so: the refusal shows it.
/// Where nothing supplies a type, the refusal says of a call what is true of it: one that took its list alone was not given too much,
/// With no last term the three close what they leave, where its two sides convert. The term is that of the same call with `refl`.
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
among : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (k : ℕ) → k + zero + zero ≡ k
among tr k = tr (k + zero + zero) (k + zero) k (rw +-zero) (simp +-zero)
ap f p = λ i. f (p i)
at-a-hypothesis P k h = rw +-zero at h
at-h W Q a b v e h = let r = rw e at h in zero
by-a-list : (f : ℕ → ℕ) (k m : ℕ) → k ≡ m → f (k + zero) ≡ f m
by-a-list f k m e = rw (+-zero, e)
by-rw f k = rw +-zero
by-rw-with-refl : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
by-rw-with-refl f k = rw +-zero refl
by-simp : (f : ℕ → ℕ) (k : ℕ) → f (k + zero + zero) ≡ f k
by-simp : (f : ℕ → ℕ) (k m : ℕ) → f (k + zero) ≡ f m
by-simp f k = simp +-zero
by-simp f k m = simp +-zero
computes : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f (zero + k)
computes f k = rw +-zero
const BASE: &str = r#"data ℕ : Type 0 where
fn admitted(c: &Checked, names: &[&str]) {
fn the_advice_for_an_ill_typed_motive_fits_the_form() {
fn the_other_shapes_stand() {
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
fn what_is_left_holds_by_reflexivity() {
fn what_is_left_is_shown() {
fn where_there_is_no_goal() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
infix 4 ◌≡◌
infixl 6 ◌+◌
no-path : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
no-path P k h = rw +-zero
refl {a = a} = λ _. a
simp-at : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
simp-at P k h = simp +-zero at h
suc m + n = suc (m + n)
the-goal : (W : ℕ → Type 0) (Q : (n : ℕ) → W n → Type 0) (a b : ℕ) (v : W a) → a ≡ b → ℕ → Q a v
the-goal W Q a b v e n = rw e ?
the-list-alone k = let q = rw +-zero in q
the-other-way : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
the-other-way f k = rw⁻¹ (← +-zero)
two-sides f k m = rw +-zero
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
with-a-term : (k : ℕ) → k + zero ≡ k
with-a-term : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
with-a-term k = let q = rw +-zero refl in q
with-a-term P k h = rw +-zero h
zero + n = n
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
