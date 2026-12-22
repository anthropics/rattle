














            ..CheckOptions::on(stack)
            allow_holes: true,
        "(let x : (x : Q ℕ) → (y : Q ℕ) → Path (Q ℕ) x y = λ x y. λ i. glue x y i in x) a b"
        "(let x : ℕ → ℕ → Pair = λ x x'. mk x x' in x) n"
        "(let x' : ℕ → ℕ → Pair = λ x' x''. mk x' x'' in x') n"
        "(let x'' : ℕ → ℕ → Pair = λ x'' x3. mk x'' x3 in x'') x'"
        "q1 : (a b : Q ℕ) → Box (Path (Q ℕ) a b) (glue a b)
        "t1 : (a b : Q ℕ) → ℕ
        "t3 {x} : (A : Type x) (x' : ℕ) → ℕ
        .as_ref()
        .clone()
        .expect("a value")
        .glued
        .value
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        check_with(&src, "lib.App", modules, options)
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let modules = &mut MemoryModules(Default::default());
        let options = CheckOptions {
        value(&c, "t1", "p"),
        value(&c, "t2", "f"),
        value(&c, "t3", "f"),
        value(&c, "t4", "f"),
        };
    );
    );
    );
    );
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    e.expect(entry)
    for name in ["q1", "q2"] {
    let c = check(
    let c = check(
    let c = check(
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    let src = format!("{PRE}{text}");
    }
    })
  box : (a : A) → Box A a
  glue : (x y : Q A) (i : 𝕀) → Q A [ i = 0 ↦ x | i = 1 ↦ y ]
  inc : A → Q A
  mk : ℕ → ℕ → Pair
  suc : ℕ → ℕ
  zero : ℕ
  → Box (Path (Q ℕ) a b) ((let x : (x : Q ℕ) → (y : Q ℕ) → Path (Q ℕ) x y = λ x y. λ i. glue x y i in x) a b)
",
",
",
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The kernel's ascription is printed as the typed `let` that one writes for it.
/// antt ascribes a constructor that is short of its arguments. In parentheses where it is applied.
/// The `let`'s name steps around a variable in view and a level parameter: a binder cannot be spelled like a level parameter.
/// The prints are read, and each converts with what it stood for.
/// The value that the one goal of `name` shows for the `let`-bound `entry`.
const PRE: &str = "\
data Box (A : Type 0) : A → Type 0 where
data Pair : Type 0 where
data Q (A : Type 0) : Type 0 where
data ℕ : Type 0 where
fn an_ascription_is_printed_as_a_typed_let() {
fn check(text: &str) -> Checked {
fn the_lets_name_is_free() {
fn the_print_is_read_back() {
fn value(c: &Checked, name: &str, entry: &str) -> String {
q1 a b v = v
q2 : (n : ℕ) → Box (ℕ → Pair) (mk n) → Box (ℕ → Pair) ((let x : ℕ → ℕ → Pair = λ x x'. mk x x' in x) n)
q2 n v = v
t1 a b = let p = glue a b in ?
t2 : ℕ → ℕ
t2 n = let f = mk n in ?
t3 A x' = let f = mk x' in ?
t4 A n = let f = mk n in ?
t4 {x} : (A : Type x) (n : ℕ) → ℕ
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
}
}
}
}
}
