// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank's solution costs as its graph, and not as its tree (spec §5.9).
//!
//! The texts: `exec n m c Q` runs n steps. Each lengthens the list `c` by one element and stores it in the memory `m`, and at the end
//! `Q` is asked of the memory. Both start as variables, so nothing computes away: the memory after n steps is n nested calls of `set`, the
//! k-th of which holds a chain of k calls of `◌++◌`. In memory each chain holds the one before it as one node. Written as a tree
//! the memory has some n² / 2 calls.

use crate::session::{Checked, DeclReport, Status, check_file};

/// What `f` makes of the checked `src`.
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn decl(c: &Checked, n: &str) -> DeclReport {
    (c.decls.iter().find(|d| d.name == n))
        .unwrap_or_else(|| panic!("no declaration {n}: {:?}", c.decls))
        .clone()
}

/// `hundreds`: how many hundred steps `size` is.
fn text(hundreds: usize, rest: &str) -> String {
    let size = format!("{}zero{}", "suc (".repeat(hundreds), ")".repeat(hundreds));
    format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌∷◌
infixr 5 ◌++◌
infixl 6 ◌+◌
infixl 7 ◌*◌

abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * m = zero
suc n * m = m + n * m

abbrev ◌++◌ : {{A : Type 0}} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

record One : Type 0 where

abbrev Mem : Type 0
Mem = List (List ℕ)

abbrev set : Mem → ℕ → List ℕ → Mem
set [] n c = c ∷ []
set (x ∷ m) zero c = c ∷ m
set (x ∷ m) (suc n) c = x ∷ set m n c

abbrev exec : ℕ → Mem → List ℕ → (Mem → Type 0) → Type 0
exec zero m c Q = Q m
exec (suc n) m c Q = let c' : List ℕ = c ++ (zero ∷ []) in exec n (set m zero c') c' Q

abbrev ten : ℕ
ten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))

abbrev size : ℕ
size = {size} * (ten * ten)

{rest}"
    )
}

const BY_A_DATA_TYPE: &str = "\
data Id {A : Type 0} (a : A) : A → Type 0 where
  refl : Id a a

abbrev rfl : {A : Type 0} {a : A} → Id a a
rfl = refl

abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. Id m m)
all m0 c0 = rfl
";

/// all the steps of `all`
fn steps(c: &Checked) -> u64 {
    let d = decl(c, "all");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    d.steps.elaboration + d.steps.kernel
}

/// [`steps`], and those of the elaboration alone, whose growth these tests hold
fn both(c: &Checked) -> (u64, u64) {
    (steps(c), decl(c, "all").steps.elaboration)
}

/// `rfl`'s hidden `a` is solved by the memory. As a tree that took 0.6 M steps at 100, 2.4 M at 200 and 9.4 M at 400, and met the step limit
/// at 800. The elaboration now grows linearly.
#[test]
fn a_solution_that_shares_costs_a_line() {
    let (all, one) = with(&text(2, BY_A_DATA_TYPE), both);
    let (_, two) = with(&text(4, BY_A_DATA_TYPE), both);
    let (all_four, four) = with(&text(8, BY_A_DATA_TYPE), both);
    assert!(all < 60_000 && all_four < 200_000, "{all}, {all_four}");
    assert!(
        two < one * 5 / 2 && four < two * 5 / 2,
        "{one}, {two}, {four}"
    );
}

/// The same where the blank is solved under a binder that conversion has gone under: a path type's end points are compared under its
/// dimension.
#[test]
fn a_solution_under_a_dimension_that_conversion_has_bound_shares_too() {
    let by_a_path = "\
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev rfl : {A : Type 0} {a : A} → Path A a a
rfl {a = a} = λ i. a

abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. Path Mem m m)
all m0 c0 = rfl
";
    let (all, one) = with(&text(2, by_a_path), both);
    let (_, two) = with(&text(4, by_a_path), both);
    assert!(all < 100_000 && two < one * 5 / 2, "{all}, {one}, {two}");
}

/// And under a TERM binder of conversion's, here the `n` of `?f n`.
#[test]
fn a_solution_under_a_variable_that_conversion_has_bound_shares_too() {
    let under_a_variable = "\
data Q : Mem → Type 0 where

abbrev ext : {f : ℕ → Mem} → ((n : ℕ) → Q (f n)) → One
ext w = record {}

abbrev all : (start : ℕ → Mem) (c0 : List ℕ) → ((n : ℕ) → exec size (start n) c0 Q) → One
all start c0 w = ext w
";
    let (all, one) = with(&text(2, under_a_variable), both);
    let (_, two) = with(&text(4, under_a_variable), both);
    assert!(all < 100_000 && two < one * 5 / 2, "{all}, {one}, {two}");
}

const ID: &str = "\
data Id {A : Type 0} (a : A) : A → Type 0 where
  refl : Id a a

abbrev rfl : {A : Type 0} {a : A} → Id a a
rfl = refl
";

/// A type former's application is a part like any other: `A` is solved by `Pair (Pair …) (Pair …)`, 24 deep, each level one node. Written
/// out that is 2²⁴ names.
#[test]
fn a_type_that_shares_costs_as_its_graph() {
    let types = "\
data Pair (A B : Type 0) : Type 0 where
  pair : A → B → Pair A B

data Box (A : Type 0) : Type 0 where
  box : Box A

abbrev empty : {A : Type 0} → Box A
empty = box

abbrev dup : ℕ → Type 0 → (Type 0 → Type 0) → Type 0
dup zero T Q = Q T
dup (suc n) T Q = let T' : Type 0 = Pair T T in dup n T' Q
