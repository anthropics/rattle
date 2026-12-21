// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::sexp;
use crate::parse_file;

const NAT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)            -- clauses are sugar for elim

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

abbrev +-idr : (m : ℕ) → m + zero ≡ m
+-idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm m n = elim m
  [ zero        ↦ sym (+-idr n)
  | suc (k → h) ↦ ap suc h ∙ sym (+-suc n k) ]

data Bool : Type 0 where
  true false : Bool

record Monoid {ℓ} (A : Type ℓ) : Type ℓ where
  ε     : A
  ◌·◌   : A → A → A
  assoc : (x y z : A) → (x · y) · z ≡ x · (y · z)

abbrev Fiber {ℓ} : {A B : Type ℓ} → (A → B) → B → Type ℓ
Fiber {A = A} f b = (a : A) × f a ≡ b

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev vlast {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vlast (x ∷ xs) = go x xs  where
  go : {k : ℕ} → A → Vec A k → A
  go x []       = x
  go x (y ∷ ys) = go y ys
";

#[test]
fn parses_the_surface_page() {
    let (toks, cst) = match parse_file(NAT, antt_terms::StackBudget::UNLIMITED) {
        Ok(x) => x,
        Err(e) => panic!("{}", e.render(NAT)),
    };
    let s = sexp::file(NAT, &toks, &cst);
    assert!(s.starts_with("(file (data ℕ"), "{s}");
    eprintln!("{s}");
}

#[test]
fn formats_the_surface_page() {
    let out = crate::fmt::format(NAT, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{}", e.render(NAT)));
    eprintln!("-----\n{out}-----");
    let again = crate::fmt::format(&out, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("reparse: {}\n{out}", e.render(&out)));
    assert_eq!(out, again, "not idempotent");
    let (t1, c1) = parse_file(NAT, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (t2, c2) = parse_file(&out, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        sexp::file(NAT, &t1, &c1),
        sexp::file(&out, &t2, &c2),
        "parse changed"
    );
}

/// A syntax tree read on a large stack is handled on a small one: the formatter formats it or
/// refuses it for its depth, its imports are listed, and it is freed.
#[test]
fn a_deep_syntax_tree_is_handled_on_a_small_stack() {
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    let nest = |open: &str, inner: &str, close: &str| {
        format!("{}{inner}{}", open.repeat(60_000), close.repeat(60_000))
