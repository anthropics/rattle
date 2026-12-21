// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion whose two calls differ in an argument that is built from a variable. A constructor over the same parts is one value, so each call
//! is made once.

use antt_elab::session::{Status, check_file};

const NATURALS: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L {ℓ} (A : Type ℓ) : Type ℓ where
  nil : L A
  cons : A → L A → L A

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

";

fn numeral(n: usize) -> String {
    (0..n).fold("zero".to_string(), |k, _| format!("(suc {k})"))
}

/// The steps of `t` in `text`, in its elaboration and in the kernel's check together.
fn steps(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&format!("{NATURALS}{text}"), stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        t.steps.elaboration + t.steps.kernel
    })
}

/// Twice the number: four times the calls, and not a doubling at each unit.
#[track_caller]
fn grows_with_the_square(text: impl Fn(&str, &str) -> String) {
    let at = |n| steps(text(&numeral(n), &numeral(n + 1)));
    let (small, large) = (at(20), at(40));
    assert!(small < 10_000 && large < 5 * small, "{small} {large}");
}

#[test]
fn a_successor_of_a_variable_is_one_value() {
    grows_with_the_square(|n, next| {
        format!(
            "abbrev cnt : ℕ → ℕ → ℕ
cnt zero x = x
cnt (suc n) x = cnt n x + cnt n (suc x)
