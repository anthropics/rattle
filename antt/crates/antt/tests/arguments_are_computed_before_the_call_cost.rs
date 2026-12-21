// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards for the evaluator's policy on arguments: a call's arguments are computed before the call.
//!
//! The evaluator's shortcuts go by the identity of values, and an argument that waited would hide its value's identity. The first six tests hold
//! texts that are a line in their size because arguments are computed, and that go to 2ⁿ or out of stack under rules that let some arguments
//! wait: the first three where the arguments of a call of a definition wait, the next three where a recursive call handed on as an argument
//! waits. The last test holds that a call which nothing reads is not made.
//!
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration and kernel steps of `t` in `PRELUDE` and then `src`; `t` must be admitted.
fn steps_of_t(src: &str) -> (u64, u64) {
    let src = format!("{PRELUDE}\n{src}");
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(
            d.status,
            Status::Admitted,
            "{src}: {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

/// `pick` is an if-then-else that is a function.
const PRELUDE: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌/◌

data Bool : Type 0 where
  true false : Bool

abbrev pick : Bool → ℕ → ℕ → ℕ
pick true x y = x
pick false x y = y

abbrev same : ℕ → ℕ
same x = x
";

/// The kernel's steps for `text` with `N` replaced by 20 and by 40 are a line in `N`.
fn is_a_line(text: &str) {
    let at = |n: u64| steps_of_t(&text.replace('N', &n.to_string())).1;
    let (small, large) = (at(20), at(40));
    assert!(large < 3 * small && large < 5_000, "{small} {large}");
}

/// Each level calls the level beneath twice, at one argument. The argument is computed, equal closed data is one value, and the
/// second call is found among those remembered.
#[test]
fn two_calls_at_one_computed_argument_are_one_call() {
    is_a_line(
        "abbrev wrap : (ℕ → ℕ) → ℕ → ℕ
wrap k s = k s

abbrev later : ℕ → ℕ → ℕ
later zero b = b
later (suc a) b = b

abbrev f : ℕ → ℕ → ℕ
f zero a = a
f (suc n) a = later (wrap (f n) (elim a [ zero ↦ 1 | suc m ↦ m ])) (wrap (f n) (elim a [ zero ↦ 1 | suc m ↦ m ]))

t : Id ℕ (f N 5) 1
t = refl
",
    );
}

/// A native operation on what a projection computes to a literal is computed at once, so the `elim` on it takes one case.
#[test]
fn a_native_operation_on_a_computed_projection_is_computed() {
    is_a_line(
        "abbrev f : ℕ → ℕ × ℕ → ℕ
f zero p = p.0
f (suc n) p = elim (p.0 / 2) [ zero ↦ f n (3, 1) | suc a ↦ f n (suc a, 1) ]

t : Id ℕ (same (f N (3, 0))) (f N (3, 0))
t = refl
",
    );
