// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal names the written `let`s.

use crate::report::{Goal, goal_text, goal_type_text};
use crate::session::{CheckOptions, MemoryModules, Status, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev len : L → ℕ
len nil = zero
len (cons _ s) = suc (len s)

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data V : ℕ → Type 0 where
  vnil : V zero
  vcons : {n : ℕ} → ℕ → V n → V (suc n)

data P (n : ℕ) : Type 0 where
  mk : P n

record R (n : ℕ) : Type 0 where
  a : ℕ
  b : a ≡ n

record S : Type 0 where
  x : ℕ
  y : ℕ

k : ℕ → ℕ → ℕ
k a b = a

get : (n : ℕ) → P n → ℕ
get n _ = n

";

/// The goal of the hole `?here` in `text`, which has no error.
fn here(text: &str) -> Goal {
    let src = format!("{PRE}{text}\n");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let mut none = MemoryModules(Default::default());
        let c = check_with(&src, "lib.App", &mut none, options);
        let f = (c.decls.into_iter().find(|d| d.name == "f")).expect("f");
        assert_eq!(f.status, Status::HasHoles, "{src}: {:?}", f.errors);
        (f.goals.into_iter())
            .find(|g| g.name.as_deref() == Some("here"))
            .expect("the hole")
    })
}

/// Each form of the goal's type is read at the hole as the type that is expected there.
fn pastes_back(text: &str) {
    let goal = here(text);
    let stated = &goal.goal.as_ref().expect("a type").glued;
    for form in [Some(stated), goal.computed.as_ref()].into_iter().flatten() {
        here(&text.replace("?here", &format!("(let it : {form} = ?here in it)")));
    }
}

/// `n` `let`s over `first`, each of which names the one before twice, and a goal that names the last.
fn doubling(first: &str, n: u32) -> String {
    let lets: String = (1..=n)
        .map(|j| format!("let a{j} : ℕ = k a{0} a{0} in ", j - 1))
        .collect();
    format!("f : L → ℕ\nf s = let a0 : ℕ = {first} in {lets}let p : a{n} ≡ zero = ?here in zero")
}

#[test]
fn a_goal_names_a_let_at_any_size() {
    for n in [1, 3, 8, 11, 13, 16, 40] {
        let text = doubling("len s", n);
        let goal = here(&text);
        assert_eq!(goal.goal.expect("a type").glued, format!("a{n} ≡ 0"));
        assert_eq!(goal.computed, None, "{n}");
        pastes_back(&text);
    }
}

/// A value that came through a solved blank is made of other nodes than the `let`'s, and is known by its definition.
#[test]
fn a_goal_names_a_let_whose_value_came_through_a_blank() {
    for n in [3, 13, 40] {
        let rest = format!("let r : P a{n} = mk in let u : P _ = r in get _ (same u ?here)");
        let text =
            doubling("len s", n).replace(&format!("let p : a{n} ≡ zero = ?here in zero"), &rest);
        let text = format!("same : {{n : ℕ}} → P n → P n → P n\nsame x _ = x\n\n{text}");
        let goal = here(&text);
        assert!(
            goal_text(&goal).contains(&format!("u ≔ r : P a{n}\n")),
            "{n}"
        );
        assert_eq!(goal.goal.expect("a type").glued, format!("P a{n}"));
        pastes_back(&text);
    }
}

/// A `let`'s definition is named below the `let` alone, not in a case of what is matched, and not for what it comes to in one case of a clause.
#[test]
fn where_a_definition_is_not_named() {
    let above =
        here("f : ℕ → ℕ\nf a = let q : P (k a a) = mk in let x : ℕ = k a a in get (k a a) ?here");
    assert!(goal_text(&above).contains("q ≔ mk : P (k a a)\n"));
    assert_eq!(above.goal.expect("a type").glued, "P x");
    let matched =
        "f : ℕ → ℕ\nf a = let x : ℕ = k a a in elim x [ zero ↦ get (k a a) ?here | suc _ ↦ a ]";
    assert_eq!(here(matched).goal.expect("a type").glued, "P (k a a)");
    pastes_back(
        "f : ℕ → ℕ → ℕ\nf (suc (suc n)) a = a\nf n a = let x : ℕ = k n a in get (k zero a) ?here",
    );
}

/// Something computes in the first `let`, so each is written out in the computed form, until that takes too many steps.
#[test]
fn a_let_in_which_something_computes_is_written_out_in_the_computed_form() {
    let computed = |n| here(&doubling("len (cons zero s)", n)).computed;
    assert_eq!(
        computed(1).as_deref(),
        Some("k (suc (len s)) (suc (len s)) ≡ 0")
    );
    assert_eq!(computed(40), None);
}

#[test]
fn the_forms_of_a_goal_under_lets() {
    let of_n = |body: &str| format!("f : ℕ → ℕ\nf n = let a : ℕ = k n n in {body}");
    for (text, shown) in [
        // one that computes beside one that does not
        (
            "f : L → ℕ\nf s = let m : ℕ = len (cons 0 s) in let c : ℕ = k (len s) 1 in let p : k m c ≡ c = ?here in zero".to_string(),
