// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which parameters of its `mod _` blocks a definition uses, as `antt report` tells it.

use crate::elab::modules::BlockUse;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const SRC: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Way : ℕ → ℕ → Type 0 where
  base : Way zero zero
  more : (n m : ℕ) → Way n m → Way (suc n) (suc n)

outside : ℕ
outside = zero

mod _ {n m : ℕ} (w : Way n m) (k : ℕ) where
  abbrev up : ℕ
  up = suc n

  by-the-body : ℕ
  by-the-body = suc k

  by-a-type : Way n m
  by-a-type = w

  by-a-sibling : ℕ → ℕ
  by-a-sibling x = by-the-body

  step : Way up up
  step = more n m w

  sealed : ℕ
  sealed = suc n

  by-a-sealed-one : Way sealed sealed → ℕ
  by-a-sealed-one _ = zero

  wrong : ℕ
  wrong = w

after : Way (up base zero) (up base zero)
after = step base zero

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

mod _ (a : ℕ) where
  outer : ℕ
  outer = zero

  mod _ (b : ℕ) where
    inner : ℕ
    inner = a

    idle : ℕ
    idle = outer

    mod _ (c : ℕ) where
      deep : ℕ
      deep = inner

  after-the-inner-block : ℕ
  after-the-inner-block = idle zero

mod _ (a b : ℕ) where
  fn : ℕ → ℕ
  fn x = x

  a-longer-spine : fn zero ≡ fn zero
  a-longer-spine = λ _. fn zero

mod _ (a : ℕ) where
  mutual
    ev : ℕ → ℕ
    ev zero = zero
    ev (suc x) = od x

    od : ℕ → ℕ
    od zero = a
    od (suc x) = ev x

  after-the-mutual-block : ℕ
  after-the-mutual-block = ev zero

mod _ (i : 𝕀) (φ : 𝔽) (p : zero ≡ zero) where
  at-a-dimension : ℕ
  at-a-dimension = p i
";

fn with<R: Send + 'static>(
    for_a_report: bool,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    antt_terms::with_large_stack(move |stack| {
        f(&check_file_with(
            SRC,
            CheckOptions {
                for_a_report,
                ..CheckOptions::on(stack)
            },
        ))
    })
}

fn of<'c>(c: &'c Checked, n: &str) -> Option<&'c BlockUse> {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    d.block_use.as_deref()
}

/// The names of the parameters at which `mask` holds.
fn names<'u>(u: &'u BlockUse, mask: &[bool]) -> Vec<&'u str> {
    (u.parameters.iter().zip(mask))
        .filter(|(_, on)| **on)
        .map(|(name, _)| name.as_str())
        .collect()
}

/// A parameter is used if the elaborated signature or body mentions it, or if the type of a used parameter does. A sibling's mention counts by what
/// the sibling uses, though in the term it is applied to all the block's parameters.
#[test]
fn what_a_definition_uses_of_its_blocks_parameters() {
    with(true, |c| {
        for (n, by_signature, used) in [
            ("up", vec![], vec!["n"]),
            ("by-the-body", vec![], vec!["k"]),
            ("by-a-type", vec!["n", "m"], vec!["n", "m", "w"]),
            ("by-a-sibling", vec![], vec!["k"]),
