













                    .collect::<Vec<_>>()
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                "no report: {:?}",
                "{goal}"
                (d.status, super::search::passes_told(d, "congruence")),
                (Status::Rejected, made),
                abbrev T : Bool → Type 0\nT true = ⊤\nT false = ⊥\n\ninfixl 6 ◌&&◌\n◌&&◌ : Bool → Bool → Bool\ntrue && b = b\nfalse && b = false\n\n\
                axiom and-l : (a b : Bool) → T (a && b) → T a\naxiom f : Bool → ℕ\naxiom g : Bool → ℕ\naxiom tp : (a : Bool) → T a → f a ≡ g a\n\n\
                axiom Le : ℕ → ℕ → Type 0\naxiom le-trans : (a b c : ℕ) → Le a b → Le b c → Le a c\naxiom Small : ℕ → Type 0\n\
                axiom u : ℕ → ℕ\naxiom v : ℕ → ℕ\naxiom scaled : (i n : ℕ) → Le i n → Small n → Both (u i) zero ≡ Both (v i) zero\n\n";
                c.decls
            "{text}"
            "{text}"
            (Status::Admitted, None),
            (Status::Rejected, Some(EK::NoProofFound)),
            )
            );
            assert_eq!(
            let c = check_file(&src, stack);
            let d = c.decls.last().expect("it");
            panic!(
            verdict(&format!("{more}{text}")),
            verdict(text),
         data Dep : Type 0 where\n  dep : (t : Two) → Of t → Dep\n\nit : (f : ℕ → ℕ) → dep one f ≡ dep two zero\nit f = search back-is",
         it : (s : ℕ) → Cold (back s) ≡ Cold s\nit s = search (back-is, same-under)",
        "data Two : Type 0 where\n  one : Two\n  two : Two\n\nabbrev Of : Two → Type 0\nOf one = ℕ → ℕ\nOf two = ℕ\n\n\
        "it : (a b : ℕ) → a ≡ b → Cold a ≡ Cold b\nit a b e = search",
        "it : (a b c : Bool) → T (a && b && c) → f a ≡ g a\nit a b c t = search (and-l, tp)",
        "it : (i n m : ℕ) → Le i n → Le n m → Small m → Both (u i) zero ≡ Both (v i) zero\nit i n m p q r = search (scaled, le-trans)",
        "it : (n : ℕ) (v : Vec (back n)) (w : Vec n) → sized (back n) v ≡ sized n w\nit n v w = search back-is",
        "it : (n s : ℕ) (v : Vec n) → cons n (back s) v ≡ cons n s v\nit n s v = search back-is",
        "it : (p : (ℕ → ℕ) ≡ Temp) (f : ℕ → ℕ) → (i : 𝕀) → Box (p i) [ i = 0 ↦ box f | i = 1 ↦ box Off ]\nit p f = search",
        "it : (P : Temp → Type 0) (by : (s : ℕ) → Cold (back s) ≡ Cold s → P (Cold s)) (s : ℕ) → P (Cold s)\nit P by s = search (by, back-is)",
        "it : (s : ℕ) → back s ≡ s\nit s = search back-is",
        "it : (s : ℕ) → box (back s) ≡ box s\nit s = search back-is",
        "it : (s : ℕ) → Cold (back s) ≡ Cold s\nit s = search back-is",
        "it : (s : ℕ) → Cold (back s) ≡ Cold s\nit s = search back-is",
        "it : (s : ℕ) → Cold s ≡ Wrap Off\nit s = search back-is",
        "it : (s : ℕ) → Wrap (Cold (back s)) ≡ Wrap (Cold s)\nit s = search back-is",
        "it : (s t : ℕ) → Both (back s) (back t) ≡ Both s t\nit s t = search back-is",
        "it : (s t : ℕ) → Both t (back s) ≡ Both t s\nit s t = search back-is",
        "it : (s t : ℕ) → Cold s ≡ Cold t\nit s t = search back-is",
        "same-under : {X Y : Type 0} (f : X → Y) (x y : X) → x ≡ y → f x ≡ f y\nsame-under f x y e = λ i. f (e i)\n\n\
        (d.status, d.errors.first().map(|e| e.kind.clone()))
        );
        );
        // (by a hypothesis; as a premise of a lemma; an argument before one whose type depends on it is the same on both sides)
        // (over a line of types that varies: the two ends' arguments are of two types, and are not compared)
        // (proved by the search that runs lemmas forward; by the one that looks to every premise; by the first of all)
        // (the later argument is a function at the one end and a number at the other: the two are not compared)
        // (two arguments, both of which differ; one of which is the same on both sides; under two constructors; with a parameter)
        // (with a general congruence lemma in the list, which does not help: its conclusion `f x ≡ f y` has `f` at its head)
        antt_terms::with_large_stack(move |stack| {
        assert_eq!(
        assert_eq!(
        assert_eq!(verdict(text), (Status::Admitted, None), "{text}");
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).unwrap_or_else(|| {
        let src = format!("{PRE}\nit : (s : ℕ) → {goal}\nit s = search back-is\n");
        });
        });
    // (a refusal lists it where a path was met, and not elsewhere)
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    for (goal, made) in [("Cold s ≡ Cold (suc s)", 1), ("Vec s", 0)] {
    for text in [
    for text in [
    for text in [
    let more = "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\ndata ⊥ : Type 0 where\n\nrecord ⊤ : Type 0 where\n\n\
    let src = format!("{PRE}\n{text}\n");
    }
    }
    }
    }
    })
  Both : ℕ → ℕ → Temp
  box : A → Box A
  Cold : ℕ → Temp
  cons : (n : ℕ) → ℕ → Vec n → Vec (suc n)
  nil : Vec zero
  Off : Temp
  sized : (n : ℕ) → Vec n → Sized
  suc : ℕ → ℕ
  Wrap : Temp → Temp
  zero : ℕ
"#;
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search L` proves a path between two applications of one constructor by its arguments' paths (spec §4.13), end to end.
/// `back` stands for a round trip that is the identity by a lemma and not by computation.
/// data type's index, depends.
/// path, or past a path that fails on the way, is not to pay for it.
/// Refused in words, and never by the kernel: two constructors; an argument's path that nothing proves; an argument that differs and on which a later argument's type, or the
/// The search with the congruence is the very last, and is made only at need. To see in which arguments a path's ends differ is to compute them, so what an earlier search proves at a
/// The status of `it`, which `text` declares, and the kind of its first error.
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
back : ℕ → ℕ
back n = n
back-is : (n : ℕ) → back n ≡ n
back-is n = λ _. n
const PRE: &str = r#"data ℕ : Type 0 where
data Box (A : Type 0) : Type 0 where
data Sized : Type 0 where
data Temp : Type 0 where
data Vec : ℕ → Type 0 where
fn a_path_between_two_applications_of_one_constructor() {
fn that_search_is_the_very_last_and_is_made_only_at_need() {
fn verdict(text: &str) -> (Status, Option<EK>) {
fn what_the_congruence_does_not_prove() {
infix 4 ◌≡◌
unfolding back
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
