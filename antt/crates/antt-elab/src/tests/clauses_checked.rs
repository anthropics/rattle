// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of the written clauses: which clauses it states, and what that costs.

use crate::session::check_file;
use crate::session::hooks::{ASKED, ONE_BY_ONE};
use antt_tree::made::About;

const TYPES: &str =
    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata B : Type 0 where\n  t f : B\n";

/// The places of the clauses of the group that begins with `name` about which the kernel is asked, each copy of a catch-all counted. The text must be admitted.
pub(super) fn stated(text: String, name: &'static str) -> Vec<u32> {
    antt_terms::with_large_stack(move |stack| {
        assert!(check_file(&text, stack).accepted(), "{text}");
        ASKED.take();
        ONE_BY_ONE.set(true);
        let c = check_file(&text, stack);
        ONE_BY_ONE.set(false);
        assert!(c.accepted(), "{text}\n{:?}", c.decls);
        let clauses =
            |it: &crate::session::hooks::Asked| it.by == name && it.about == About::Clause;
        ASKED
            .take()
            .into_iter()
            .filter(clauses)
            .map(|it| it.at)
            .collect()
    })
}

/// How many clauses of `g`'s group the check states.
fn checked(text: &str) -> usize {
    let first = if text.contains("mutual") { "o" } else { "g" };
    stated(format!("{TYPES}{text}"), first).len()
}

/// The kind of `name`'s first error.
fn refused(text: &str, name: &'static str) -> String {
    let text = format!("{TYPES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        d.errors.first().expect("refused").kind.name()
    })
}

/// A single clause of variables is checked when a nested match stands in a later statement of a `do` block, as it is under a λ.
#[test]
fn a_match_in_a_later_statement_of_a_do_block_is_checked() {
    let bind = "infixl 1 ◌>>=◌\nabbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nx >>= k = k x\ng : ℕ → ℕ\n";
    let form = "elim a [ zero ↦ zero | suc zero ↦ zero | suc (suc k) ↦ k ]";
    let by_a_lambda = checked(&format!("{bind}g x = x >>= λ a. {form}\n"));
    assert!(by_a_lambda > 0);
    let in_a_block = checked(&format!("{bind}g x = do a ← x; {form}\n"));
    assert_eq!(in_a_block, by_a_lambda);
}

/// Each first clause has a constructor only in its last argument, so the compiler splits that one first, which makes `y` a constructor. The check reads from the left, and meets an index
/// that computes only once `y` is known.
#[test]
fn an_index_equation_waits_for_a_later_pattern() {
    let types = "data E : B → Type 0 where\n  e : E t\n  e2 : E f\n\
        abbrev k : B → ℕ → ℕ\nk t u = suc u\nk f u = zero\n\
        abbrev not : B → B\nnot t = f\nnot f = t\n\
        abbrev El : B → Type 0\nEl t = ℕ → ℕ\nEl f = ℕ\n";
    for (clauses, text) in [
        (
            3,
            "data D : ℕ → Type 0 where\n  c : (m : ℕ) → D m\n\
             g : (y : B) (u : ℕ) → D (k y u) → E y → ℕ\n\
             g y u d e2 = zero\ng y u (c (suc zero)) e = zero\ng y u (c (suc (suc v))) e = v\n",
        ),
        (
            4,
            "data W (y : B) (u : ℕ) : ℕ → Type 0 where\n  w : W y u (k y u)\n\
             g : (y : B) (u n : ℕ) → W y u n → B → E y → ℕ\n\
             g y u n x b e2 = zero\ng y u (suc m) w t e = m\ng _ _ n _ _ _ = n\n",
        ),
        (
            5,
            "data W (y : B) (u : ℕ) : ℕ → Type 0 where\n  w : W y u (suc (k y u))\n\
             g : (y : B) (u n : ℕ) → W y u n → B → E y → ℕ\n\
             g y u n x b e2 = zero\ng y u (suc (suc m)) w t e = m\ng _ _ n _ _ _ = n\n",
        ),
        // (the second index is met while the type that it stands at is stuck)
        (
            4,
            "data D : (b : B) → El b → Type 0 where\n  c : D t (λ n. n)\n  c2 : B → D t (λ n. n)\n  c3 : (n : ℕ) → D f n\n\
             g : (y : B) (x : El (not y)) → D (not y) x → E y → ℕ\n\
             g y x d e = zero\ng y x (c2 t) e2 = x zero\ng _ _ _ _ = suc zero\n",
        ),
    ] {
        assert_eq!(checked(&format!("{types}{text}")), clauses, "{text}");
    }
}

const LONG: &str = "data L (a b c d e h i j : Type 0) : Type 0 where\n  l m : L a b c d e h i j\n\
    data E : ℕ → ℕ → Type 0 where\n  same : (k : ℕ) → E k k\n  any : (a b : ℕ) → E a b\nshut : ℕ\nshut = zero\nat : (n : ℕ) → Id ℕ n n\nat n = refl\n";

/// `text` with six or more binders at `W` long enough to be typed once for several clauses.
fn long(text: &str) -> String {
    format!("{LONG}{}", text.replace('W', "L ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ"))
}

#[test]
fn clauses_that_share_their_leading_variables_are_each_stated() {
    for (clauses, text) in [
        // names swapped and left out
        (
            3,
            "g : (p q r s u v : W) (a b : ℕ) → ℕ → Id ℕ a a\ng p q r s u v a b zero = at a\n\
             g v u s r q p b a (suc zero) = at b\ng _ _ _ _ _ _ x _ (suc (suc k)) = at x\n",
        ),
        // a leading variable that one clause's index solves
        (
            3,
            "g : (p q r s u v : W) (a b c : ℕ) → E b c → B → ℕ\ng p q r s u v a b c (same k) t = k\n\
             g p q r s u v x y z (any _ _) t = z\ng p q r s u v x y z e f = x\n",
        ),
        // two lengths of shared binders
        (
            5,
            "g : (a b c d e h i j k : W) → ℕ → ℕ\ng a b c d e h i j l zero = zero\ng a b c d e h i j m zero = suc zero\n\
             g a b c d e h l j k (suc n) = zero\ng a b c d e h m l k (suc n) = g a b c d e h m l k n\n\
             g a b c d e h m m k (suc n) = g a b c d e h m m k n\n",
        ),
        // dropped text that names the function, between two clauses
        (
            3,
            "g : (p q r s u v : W) → ℕ → B → ℕ\ng p q r s u v zero x = zero\n\
             g p q r s u v (suc k) t = (λ (y : Id ℕ (g p q r s u v k t) (g p q r s u v k t)). k) refl\ng p q r s u v (suc k) f = k\n",
        ),
        // a member at a pretype beside it
        (
            4,
            "mutual\n  o : (p q r s u v : W) → ℕ → (i : 𝕀) → ℕ [ ]\n  o p q r s u v zero = λ i. zero\n  o p q r s u v (suc k) = λ i. g p q r s u v k\n\
             \x20 g : (p q r s u v : W) → ℕ → ℕ\n  g p q r s u v zero = zero\n  g p q r s u v (suc k) = o p q r s u v k 0\n",
        ),
        // a level, a hypothesis in front, and a module's parameter that the function's type names
        (
            2,
            "mod _ {ℓ} (A : Type ℓ) where\n  g : (p q r s u v : W) (a : A) → ℕ → A × Id ℕ shut zero\n  unfolding shut\n\
             \x20 g p q r s u v a zero = (a , refl)\n  g p q r s u v a (suc k) = g p q r s u v a k\n",
        ),
    ] {
        assert_eq!(checked(&long(text)), clauses, "{text}");
    }
}

/// The kernel is handed another right side for one clause, the first or a later one.
#[test]
fn a_clause_under_shared_binders_is_refused_if_it_does_not_hold() {
    for [first, second] in [["honest t f", "f"], ["t", "honest f t"]] {
        let text = long(&format!(
            "abbrev g : (p q r s u v : W) → B → B\ng p q r s u v t = {first}\ng p q r s u v f = {second}\n"
        ));
        let text = format!("{TYPES}{}{text}", super::HONEST_AND_LIAR);
