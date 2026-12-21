// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A path or a cube is applied to its dimensions like a function, `p i`: the surface language has one application, and antt prints that.

use crate::session::{Checked, check_file};

fn with<R: Send + 'static>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = text.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// The names of the declarations that were refused. Nothing may have stopped the file.
fn refused(c: &Checked) -> Vec<String> {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter())
        .filter(|d| !d.errors.is_empty())
        .map(|d| d.name.clone())
        .collect()
}

/// What antt prints where a λ's variable is the path, so that the text alone does not say that it is one; and each print, put in the
/// definition's place, is admitted at the definition's type. What is applied further just goes on, with no parentheses.
#[test]
fn it_is_printed_as_it_is_written_and_the_print_is_read() {
    let decls = "abbrev back : (A : Type 0) (a b : A) → Prim.Path A a b → Prim.Path A a b
back A a b p = λ i. p i

abbrev diag : (A : Type 0) (a : A) → ((k l : 𝕀) → A [ k = 0 ↦ a | k = 1 ↦ a | l = 0 ↦ a | l = 1 ↦ a ]) → Prim.Path A a a
diag A a s = λ i. s i i

abbrev on : (A : Type 0) (f g : A → A) → Prim.Path (A → A) f g → (x : A) → Prim.Path A (f x) (g x)
on A f g p x = λ i. p i x

abbrev twice : (A : Type 0) (a : A) → Prim.Path (Prim.Path A a a) (λ i. a) (λ i. a) → Prim.Path A a a
twice A a s = λ i. s i i
";
    let shown = with(decls, |c| {
        ["back", "diag", "on", "twice"]
            .map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}")))
    });
    assert_eq!(
        shown,
        [
            "λ A a b p. λ i. p i",
            "λ A a s. λ i. s i i",
            "λ A f g p x. λ i. p i x",
            "λ A a s. λ i. s i i",
        ]
    );
    let again = format!(
        "back' : (A : Type 0) (a b : A) → Prim.Path A a b → Prim.Path A a b
back' = {}

diag' : (A : Type 0) (a : A) → ((k l : 𝕀) → A [ k = 0 ↦ a | k = 1 ↦ a | l = 0 ↦ a | l = 1 ↦ a ]) → Prim.Path A a a
diag' = {}

on' : (A : Type 0) (f g : A → A) → Prim.Path (A → A) f g → (x : A) → Prim.Path A (f x) (g x)
on' = {}

twice' : (A : Type 0) (a : A) → Prim.Path (Prim.Path A a a) (λ i. a) (λ i. a) → Prim.Path A a a
twice' = {}
",
        shown[0], shown[1], shown[2], shown[3]
    );
    assert_eq!(with(&again, refused), [""; 0]);
}

/// A case of an `elim` whose method is a path and no abstraction is written applied to the dimension that the pattern names, `loop i ↦ p i`.
/// Here the method is itself a path applied, `sq r`, and the case just goes on: `loop i ↦ sq r i`, which antt reads. (A written case
