// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refused declaration is told how its patterns read a bare name that may have been meant otherwise ([`crate::scope::Admit::patterns_read`]):
//! a variable that hides an item, and a constructor where a refusal stands at it.

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ _. a

";

fn check(text: &str) -> (String, Checked) {
    let src = format!("{PRE}{text}");
    let text = src.clone();
    let checked =
        antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)));
    (text, checked)
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter())
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
}

/// The notes of `d` that tell of a pattern's variable, each with the text at its place.
fn told<'c>(src: &'c str, d: &'c DeclReport) -> Vec<(&'c str, &'c str)> {
    (d.notes.iter())
        .filter(|(_, words)| words.contains("binds a new variable, hiding"))
        .map(|(at, words)| (at.text(src), words.as_str()))
        .collect()
}

/// Whoever writes `refl` in a pattern at a path type may mean a match. It is a variable, and the `refl` on the right is that variable,
/// so the refusal speaks of the variable's type. A note at the pattern says what was read.
#[test]
fn a_refused_clause_is_told_of_the_variable_that_hides_a_definition() {
    let (src, c) = check("t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n");
    let t = decl(&c, "t");
    assert_eq!(t.status, Status::Rejected, "{:?}", t.errors);
    assert_eq!(
        told(&src, t),
        [(
            "refl",
            "the pattern `refl` binds a new variable, hiding the definition `refl`: only a constructor can be matched"
        )]
    );
}

/// Of a type's name, of a `where` function's patterns, and once for a `mutual` block.
#[test]
fn it_is_told_of_whatever_item_the_variable_hides_and_wherever_the_pattern_stands() {
    let (src, c) = check("f : Type 0 → ℕ\nf ℕ = ℕ\n");
    let said = told(&src, decl(&c, "f"));
    assert!(
        said.len() == 1 && said[0].1.contains("hiding the data type `ℕ`"),
        "{said:?}"
    );
    let (src, c) =
        check("g : ℕ → ℕ\ng n = go n n\n  where\n    go : ℕ → ℕ → ℕ\n    go refl m = refl m\n");
    let said = told(&src, decl(&c, "g"));
    assert!(
        said.len() == 1 && said[0].0 == "refl",
        "{said:?} {:?}",
        decl(&c, "g").errors
    );
    let (src, c) = check(
        "mutual\n  a : (n m : ℕ) → n ≡ m → m ≡ n\n  a n m refl = refl\n\n  b : ℕ → ℕ\n  b n = n\n",
    );
    let said: Vec<_> = (c.decls.iter()).flat_map(|d| told(&src, d)).collect();
    assert!(said.len() == 1 && said[0].0 == "refl", "{said:?}");
}

/// Nothing is said of a declaration that is admitted, of a variable that hides nothing, or of a constructor, which is matched. What a
/// refused declaration bound is not said of the next, also where the first fell in scope checking. A spelling is told once,
/// however many clauses bind it. One that means a variable there hides that variable, no item. And a declaration that was not
/// checked, because it depends on a refused one, is told nothing.
#[test]
fn it_is_told_of_a_refusal_alone_and_of_that_declarations_own_patterns() {
    let (src, c) = check(
        "s : (n m : ℕ) → n ≡ m → n ≡ m\ns n m refl = refl\n\nt : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n\nu : ℕ → ℕ → ℕ\nu zero p = u\nu (suc k) p = p\n",
    );
