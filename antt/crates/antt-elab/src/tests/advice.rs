





























                left.advice(),
                left.hosts(),
                left.raising().collect::<Vec<_>>()
            "a tuple needs a type here (note: give it one)"
            "{name}"
            "{name}"
            "{whole}"
            (
            (None, Some(crate::span::Handle(5)), vec![RunLimit::Steps])
            ),
            .advise("or annotate it"),
            .advise("use a typed `let`")
            .clone()
            .decls
            .decls
            .decls
            .iter())
            .iter())
            .iter())
            advised.lines_of_what_was_found(0, &|_| None),
            e.lines(0).concat(),
            e.lines_of_what_was_found(0, &|_| None).concat(),
            e.words(),
            e.words(),
            format!(" has not the type `{other}`")
            format!("the term `{long}` at "),
            format!("{}; {advice}", e.message.finding()),
            format!("{}; {advice}", e.message.finding()),
            found.lines(0)
            left.to_string(),
            place,
            whole.contains(paragraph) && !found.contains(paragraph),
        "1:1: CannotInfer: a tuple needs a type here; use a typed `let`"
        "a tuple needs a type here",
        "a tuple needs a type here",
        "a tuple needs a type here",
        "a tuple needs a type here",
        "a tuple needs a type here; use a typed `let`"
        "a tuple needs a type here; use a typed `let`\n(an aside)"
        "a tuple needs a type here\n(an aside); use a typed `let`"
        "{lines:?}"
        "{said:?}"
        "{said:?}"
        ("bare", "to match on a value `e`, write `elim e [ … ]`"),
        ("constructor", "a typed `let`"),
        ("endpoint", "a typed `let`"),
        ("form", "a typed `let x : T"),
        ("glued", "a signature"),
        ("lambda", "a typed `let`"),
        ("match", "a typed `let`"),
        ("named", "write the field's pattern alone"),
        ("numeral", "a typed `let`"),
        ("stuck", "write a function by clauses"),
        ("system", "a typed `let`"),
        ("tuple", "a typed `let`"),
        (&EK::NoProofFound, &EK::NoProofFound)
        (&one.kind, &two.kind),
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
        );
        );
        );
        );
        );
        );
        );
        .append(Part::ToDo(" (note: give it one)".into()));
        .collect::<Vec<_>>()
        .collect::<Vec<_>>()
        .collect::<Vec<_>>()
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .message
        ["a tuple needs a type here", "  (an aside)"]
        ],
        advised.advice().as_deref(),
        advised.advise("or annotate it").advice().as_deref(),
        advised.lines_of_what_was_found(0, &|_| None),
        advised.render("t"),
        advised.words(),
        advised.words(),
        assert!(
        assert!(!e.message.finding().contains(remedy), "{name}: {e:?}");
        assert!(!e.message.finding().contains(remedy), "{name}: {e:?}");
        assert!(advice.contains(remedy), "{name}: {e:?}");
        assert!(advice.starts_with(remedy), "{name}: {e:?}");
        assert!(found.starts_with("`search`: no proof of `P "), "{found}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(e.kind, EK::CannotInfer, "{name}: {e:?}");
        assert_eq!(left, found.message);
        assert_ne!(advised.message, found.message);
        crate::m![
        EK::CannotInfer,
        EK::CannotInfer,
        EK::CannotInfer,
        EK::CannotInfer,
        EK::TypeMismatch,
        expected.map(|(n, _)| n),
        expected.map(|(n, _)| n),
        found
        found.clone().advise("use a typed `let`"),
        found.clone().advise_perhaps("use a typed `let`"),
        later.words(),
        let (whole, found) = (
        let advice = e.advice().unwrap_or_default();
        let advice = e.advice().unwrap_or_default();
        let left = advised.message.without_the_advice();
        lines.len() > 1 && lines.concat().contains("at THEIR PLACE has not"),
        panic!("{said:?}")
        said.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        said.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        Some("use a typed `let`; or annotate it")
        Some("use a typed `let`\n(an aside)")
        Span::default(),
        Span::default(),
        Span::default(),
        Span::default(),
        Span::default(),
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (advised after the aside was put: the aside stands in what was found already)
    // (advised afterward, it still has the aside once)
    // (advised again after the aside: that goes too)
    // (the control: with the advice, that leads)
    // a message that advises nothing is what it was
    // each refused declaration, with the first words of its advice
    // each refused declaration, with the remedy that its advice names
    ] {
    ];
    ];
    advised.message.add_aside("(an aside)");
    advised.message.add_aside("(an aside)");
    advised.message.add_aside("(an aside)");
    assert!(
    assert!(!lines.concat().contains("write `c`"), "{lines:?}");
    assert!(one.message.advice().is_some() && one.message.advice() == two.message.advice());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(advised.advice().as_deref(), Some("use a typed `let`"));
    assert_eq!(advised.lines_spelling(0, &theirs)[0], "write `c`");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(advised.message.without_the_advice(), unadvised.message);
    assert_eq!(again.message.without_the_advice(), unadvised.message);
    assert_eq!(found.advice(), None);
    assert_eq!(found.message.without_the_advice(), found.message);
    assert_eq!(found.words(), "a tuple needs a type here");
    assert_eq!(later.message.without_the_advice(), unadvised.message);
    assert_eq!(lines, found.lines_spelling(0, &theirs));
    assert_eq!(plain.advice(), None);
    assert_eq!(plain.words(), "a tuple needs a type here\n(an aside)");
    assert_ne!(one.message.found(), two.message.found());
    const SRC: &str = "\
    const SRC: &str = "\
    const SRC: &str = "\
    for ((name, e), (_, remedy)) in said.iter().zip(expected) {
    for ((name, e), (_, remedy)) in said.iter().zip(expected) {
    for advised in [
    for e in [one, two] {
    found
    found.message.of_the_hosts(crate::span::Handle(5));
    found.message.speaks_of_raising(RunLimit::Steps);
    later.message.add_aside("(an aside)");
    let (long, other) = ("a".repeat(120), "b".repeat(120));
    let [(_, one), (_, two)] = &said[..] else {
    let advised = found.advise("use a typed `let`");
    let advised = found.clone().advise("write `c`");
    let again = advised.clone().advise("or annotate it");
    let expected = [
    let expected = [
    let found = ElabError::new(
    let found = ElabError::new(
    let found = ElabError::new(
    let found = ElabError::new(
    let later = unadvised.clone().advise("use a typed `let`");
    let lines = advised.lines_of_what_was_found(0, &theirs);
    let mut advised = found.advise("use a typed `let`");
    let mut advised = found.clone().advise("use a typed `let`");
    let mut found = ElabError::new(
    let mut later = plain.advise("use a typed `let`");
    let mut plain = found.clone();
    let mut unadvised = found.clone();
    let paragraph = "what is tried: ";
    let place = Place::new(src, &crate::span::LineMap::new(src), Span::new(1, 2));
    let said = super::with_large_stack(move |_| {
    let said = super::with_large_stack(move |_| {
    let said = super::with_large_stack(move |_| {
    let src = "ab";
    let theirs = |part: &Part| matches!(part, Part::Place(_)).then(|| "THEIR PLACE".to_string());
    plain.message.add_aside("(an aside)");
    plain.message.add_aside("(an aside)");
    unadvised.message.add_aside("(an aside)");
    use crate::message::{Part, Place};
    use crate::message::{Part, RunLimit};
    }
    }
    }
    }
    });
    });
    });
    };
  isz : IsZ zero
  mk : One
  mk : Two
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An error's advice stands apart from what it found: `message.finding()` says
//! print them.
//! what was found, `advice` what to write instead, and `words` is the two as antt's own front ends
/// An aside that was put after the advice is no advice. It stays, after what was found: where it stands in a message that advises nothing.
/// In lines that are too long for one, where the advice would lead: what was found is laid out as a message is that never had the advice, in the caller's own spelling.
/// What it is for: `search` gives its standing paragraph as advice, the same for every call of one form. So a front end tells what was found at each call, and the paragraph once.
/// What was found can be had without the advice, as a message and in lines ([`crate::message::Message::without_the_advice`]). All else that the message holds stays: the hints among
/// what was found, which limits it speaks of raising, a host's handle.
abbrev bare : ℕ
abbrev constructor : ℕ
abbrev endpoint : ℕ
abbrev form : (n m : ℕ) → n ≡ m → m ≡ m
abbrev glued : ℕ
abbrev lambda : ℕ
abbrev match : ℕ
abbrev named : ℕ → ℕ
abbrev numeral : ℕ
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev stuck : (n : ℕ) → IsZ (n + zero) → ℕ
abbrev system : ℕ
abbrev tuple : ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
bare = elim [ zero ↦ zero | suc n ↦ zero ]
constructor = let k = mk in zero
data IsZ : ℕ → Type 0 where
data One : Type 0 where
data Two : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
endpoint = let k = 0 in zero
fn a_term_that_needs_a_type_advises_apart_from_saying_so() {
fn an_aside_stands_last_and_once() {
fn an_aside_stays_where_the_advice_goes() {
fn the_clause_compiler_advises_apart_from_saying_what_it_found() {
fn the_standing_paragraph_of_search_can_be_told_once() {
fn the_words_are_the_message_and_then_the_advice() {
fn what_was_found_is_had_without_the_advice() {
fn what_was_found_is_laid_out_in_the_callers_spelling() {
form n m e = let q = rw e refl in q
glued = let k = vin 0 zero zero in zero
infix 4 ◌≡◌
infixl 6 ◌+◌
lambda = let k = λ x. x in zero
match = let k = elim [ zero ↦ zero | suc n ↦ zero ] in zero
named (suc (n → h)) = h
named zero = zero
numeral = let k = 2 in zero
one : (P : ℕ → Type 0) (n : ℕ) → P n
one P n = search
refl {a = a} = λ _. a
stuck n z = elim z [ isz ↦ λ e₁ e₂. suc n ]
suc k + m = suc (k + m)
system = let k = [ ] in zero
tuple = let k = (zero , zero) in zero
two : (P : ℕ → Type 0) (m n : ℕ) → P (suc m)
two P m n = search
use crate::elab::error::{ElabError, ElabErrorKind as EK};
use crate::session::check_file;
use crate::span::Span;
zero + m = m
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
