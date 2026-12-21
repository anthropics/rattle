// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error's advice stands apart from what it found: `message.finding()` says
//! what was found, `advice` what to write instead, and `words` is the two as antt's own front ends
//! print them.

use crate::elab::error::{ElabError, ElabErrorKind as EK};
use crate::session::check_file;
use crate::span::Span;

#[test]
fn the_words_are_the_message_and_then_the_advice() {
    let found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    assert_eq!(found.advice(), None);
    assert_eq!(found.words(), "a tuple needs a type here");
    let advised = found.advise("use a typed `let`");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(advised.advice().as_deref(), Some("use a typed `let`"));
    assert_eq!(
        advised.words(),
        "a tuple needs a type here; use a typed `let`"
    );
    assert_eq!(
        advised.render("t"),
        "1:1: CannotInfer: a tuple needs a type here; use a typed `let`"
    );
    assert_eq!(
        advised.advise("or annotate it").advice().as_deref(),
        Some("use a typed `let`; or annotate it")
    );
}

#[test]
fn an_aside_stands_last_and_once() {
    let found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    let mut plain = found.clone();
    plain.message.add_aside("(an aside)");
    plain.message.add_aside("(an aside)");
    assert_eq!(plain.words(), "a tuple needs a type here\n(an aside)");
    assert_eq!(plain.advice(), None);
    // (advised afterward, it still has the aside once)
    let mut later = plain.advise("use a typed `let`");
    later.message.add_aside("(an aside)");
    assert_eq!(
        later.words(),
        "a tuple needs a type here\n(an aside); use a typed `let`"
    );
    let mut advised = found.advise("use a typed `let`");
    advised.message.add_aside("(an aside)");
    advised.message.add_aside("(an aside)");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(
        advised.words(),
        "a tuple needs a type here; use a typed `let`\n(an aside)"
    );
}

#[test]
fn a_term_that_needs_a_type_advises_apart_from_saying_so() {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data One : Type 0 where
  mk : One

data Two : Type 0 where
  mk : Two

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev endpoint : ℕ
endpoint = let k = 0 in zero

abbrev numeral : ℕ
numeral = let k = 2 in zero

abbrev lambda : ℕ
lambda = let k = λ x. x in zero

abbrev tuple : ℕ
tuple = let k = (zero , zero) in zero

abbrev match : ℕ
match = let k = elim [ zero ↦ zero | suc n ↦ zero ] in zero

abbrev system : ℕ
system = let k = [ ] in zero

abbrev glued : ℕ
glued = let k = vin 0 zero zero in zero

abbrev form : (n m : ℕ) → n ≡ m → m ≡ m
form n m e = let q = rw e refl in q

abbrev constructor : ℕ
constructor = let k = mk in zero
";
    let said = super::with_large_stack(move |_| {
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
            .decls
            .iter())
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .collect::<Vec<_>>()
    });
    // each refused declaration, with the remedy that its advice names
    let expected = [
        ("endpoint", "a typed `let`"),
        ("numeral", "a typed `let`"),
        ("lambda", "a typed `let`"),
        ("tuple", "a typed `let`"),
        ("match", "a typed `let`"),
        ("system", "a typed `let`"),
        ("glued", "a signature"),
        ("form", "a typed `let x : T"),
        ("constructor", "a typed `let`"),
    ];
    assert_eq!(
        said.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        expected.map(|(n, _)| n),
        "{said:?}"
    );
    for ((name, e), (_, remedy)) in said.iter().zip(expected) {
        assert_eq!(e.kind, EK::CannotInfer, "{name}: {e:?}");
        let advice = e.advice().unwrap_or_default();
        assert!(advice.contains(remedy), "{name}: {e:?}");
        assert!(!e.message.finding().contains(remedy), "{name}: {e:?}");
        assert_eq!(
            e.words(),
            format!("{}; {advice}", e.message.finding()),
            "{name}"
        );
    }
}

#[test]
fn the_clause_compiler_advises_apart_from_saying_what_it_found() {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data IsZ : ℕ → Type 0 where
  isz : IsZ zero

abbrev stuck : (n : ℕ) → IsZ (n + zero) → ℕ
stuck n z = elim z [ isz ↦ λ e₁ e₂. suc n ]

abbrev bare : ℕ
bare = elim [ zero ↦ zero | suc n ↦ zero ]

abbrev named : ℕ → ℕ
named zero = zero
named (suc (n → h)) = h
";
    let said = super::with_large_stack(move |_| {
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
