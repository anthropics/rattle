// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of goals and hovers are printed with the implicit arguments that a reading of the print does not find (`elab/read_again.rs`).

use crate::session::{Status, check_file};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  [] : List A
  cons : A → List A → List A

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infix 4 ◌≋◌
◌≋◌ : {A : Type 0} → A → A → Type 0
x ≋ y = ℕ

none : {A : Type 0} → List A
none = []

append : {A : Type 0} → List A → List A → List A
append xs ys = ys

length : {A : Type 0} → List A → ℕ
length xs = zero

map : {A B : Type 0} → (A → B) → List A → List B
map f xs = []

abbrev Tup : ℕ → Type 0
Tup zero = ℕ
Tup (suc n) = ℕ × ℕ

first : ℕ × ℕ → ℕ
first p = p.0

data Tag (n : ℕ) : Type 0 where
  tag : Tag n

box : {A : Type 0} → A → A
box a = a

data Two (A B : Type 0) : Type 0 where
  two : A → B → Two A B

Of : {n : ℕ} → Two (Tup n) (Tag n) → Type 0
Of x = ℕ

second : {A B : Type 0} → A → A → B → B
second a b c = c

ap : {B D : Type 0} → B → (B → ℕ) → D → Two B D
ap b f d = two b d

record Eq (A : Type 0) : Type 1 where
  same : A → A → Type 0

Same : {A : Type 0} ⦃e : Eq A⦄ → A → A → Type 0
Same ⦃e⦄ x y = e.same x y

abbrev T : ℕ → Type 0
T n = ℕ

axiom any : {A : Type 0} → A
";

/// Each type is shown as the goal and as a line of the context, and its print is admitted as the type of a `let`.
#[test]
fn an_argument_is_written_only_if_the_reading_does_not_find_it() {
    let cases = [
        // all that are left out are found
        (
            "(xs : List ℕ)",
            "map (λ x. x) xs ≋ xs",
            "map (λ x. x) xs ≋ xs",
        ),
        (
            "(v : Vec ℕ zero)",
            "vcons zero v ≋ vcons zero vnil",
            "vcons 0 v ≋ vcons 0 vnil",
        ),
        ("(xs : List ℕ)", "none ≋ xs", "none ≋ xs"),
        // of those that are one blank, the outermost
        (
            "(n : ℕ)",
            "length {A = ℕ} (append none none) ≋ n",
            "length {A = ℕ} (append none none) ≋ n",
        ),
        // rather the one that is the blank than the operator's, which holds it
        (
            "(xs : List ℕ)",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
        ),
        (
            "(n : ℕ)",
            "◌≋◌ {A = List ℕ} [] []",
            "◌≋◌ {A = List ℕ} [] []",
        ),
        // one that the rule leaves out: the `elim` waits until its type has computed
        (
            "(l : List ℕ) (p : ℕ × ℕ) (t : Tag (suc zero))",
            "Of {n = suc zero} (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
            "Of (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
        ),
        // beside a look-up, and under a dimension
        (
            "⦃e : Eq (List ℕ)⦄ (xs : List ℕ)",
            "Same none xs",
            "Same none xs",
        ),
        ("(p : 𝕀 → List ℕ) (i : 𝕀)", "none ≋ p i", "none ≋ p i"),
    ];
    for (binders, ty, shown) in cases {
        let text = |h: &str, body: &str| {
            format!("{PRE}\nmod _ {binders} where\n  f : {h} → {ty}\n  f h = {body}\n")
        };
        let (holed, pasted) = (
            text(&format!("({ty})"), "?"),
            text("ℕ", &format!("let it : {shown} → ℕ = λ _. zero in any")),
        );
