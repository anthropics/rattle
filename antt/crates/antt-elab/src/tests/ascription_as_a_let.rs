// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel's ascription is printed as the typed `let` that one writes for it.

use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Q (A : Type 0) : Type 0 where
  inc : A → Q A
  glue : (x y : Q A) (i : 𝕀) → Q A [ i = 0 ↦ x | i = 1 ↦ y ]

data Pair : Type 0 where
  mk : ℕ → ℕ → Pair

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, options)
    })
}

/// The value that the one goal of `name` shows for the `let`-bound `entry`.
fn value(c: &Checked, name: &str, entry: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    e.expect(entry)
        .value
        .as_ref()
        .expect("a value")
        .glued
        .clone()
}

/// antt ascribes a constructor that is short of its arguments. In parentheses where it is applied.
#[test]
fn an_ascription_is_printed_as_a_typed_let() {
    let c = check(
        "t1 : (a b : Q ℕ) → ℕ
t1 a b = let p = glue a b in ?
