









                        "all that is in scope at an `elim` expression is bound outside the match"
                        "write a function by clauses, with the index's variable as an argument"
                    "a constructor pattern stands where the indices have already decided the value `{decided}`"
                    && words.contains(
                    && words.contains(
                    )
                    ),
                 f v = elim v [ cons {n = zero} xs ↦ zero ]\n",
                !words.contains("missing") && !words.contains("no case"),
                "(m : ℕ) → Vec ℕ (suc (suc m)) → ℕ",
                "(m : ℕ) → Vec ℕ (suc m) → ℕ",
                "(m : ℕ) → Vec ℕ m → ℕ",
                "`0` = `m`",
                "`0` = `m`",
                "`0` = `m`",
                "an `elim … as` has a case for every constructor of `B`, and none is written for `e`"
                "cons {n = suc ",
                "data L : ℕ → Type 0 where\n  cons : {n : ℕ} → Vec ℕ n → L (suc zero)\nabbrev f : L (suc zero) → ℕ\n\
                "data P : Type 0 where\n  p : {n : ℕ} → Vec ℕ n → P\nabbrev f : P → ℕ\nf v = elim v [ p (cons {n = zero} x xs) ↦ x ]\n",
                "elim v [ cons x (cons y nil) ↦ y | cons x (cons y (cons z zs)) ↦ z ]",
                "elim v [ cons x (cons {n = zero} y nil) ↦ y | cons x (cons {n = suc k} y (cons z zs)) ↦ z ]",
                "elim v [ cons x nil ↦ x | cons x (cons y ys) ↦ y ]",
                "elim v [ cons {n = suc k} x nil ↦ x | cons {n = suc k} x (cons y ys) ↦ y ]",
                "elim v [ cons {n = zero} x nil ↦ x | cons {n = suc k} x (cons y ys) ↦ y ]",
                "elim v [ cons {n = zero} x xs ↦ x ]",
                "elim v as (λ w. ℕ) [ b (cons {n = zero} x xs) ↦ x ]",
                "m",
                "m",
                "m",
                "m",
                "p nil ↦ …",
                "{elim}: {words}"
                "{elim}: {words}"
                "{elim}: {words}"
                "{VEC}abbrev g : (m : ℕ) → Vec ℕ (suc m) → ℕ\ng zero (cons x nil) = x\ng (suc k) (cons x (cons y ys)) = y\n"
                "{VEC}abbrev h : (m : ℕ) → Vec ℕ (suc m) → ℕ\nh zero (cons x nil) = x\nh (suc k) (cons x (cons y ys)) = y\n"
                "{words}"
                && words.contains("in the case `t3 {m = m} {n = n}`"),
                )) && words.contains("match on the argument that the value came from"),
                AT_B,
                AT_TWO,
                AT_VEC,
                AT_VEC,
                words.starts_with("no case of the `elim` covers ") && words.contains(case),
                words.starts_with(&format!(
                words.starts_with(&format!("cannot solve the index equation {equation}"))
             abbrev c : (a : ℕ) → T a zero → ℕ\nc a t3z = zero\n";
             abbrev f : (a b : ℕ) → T (a + b) zero → ℕ\nf a b v = elim v [ t3z ↦ zero ]\n\
             abbrev f : (a x : ℕ) → T (pr a x) → ℕ\nf a x v";
             abbrev f : (m : ℕ) → Vec ℕ (suc m) → ℕ\nf m v";
             data T : ℕ → ℕ → Type 0 where\n  t3 : {m n : ℕ} → T (suc m) (suc n)\n  t3z : {m n : ℕ} → T m n\n\
             f m v = elim v as (λ w. ℕ) [ b (cons {{n = zero}} x xs) ↦ x ]\n"
             infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\
            "{VEC}data B (k : ℕ) : Type 0 where\n  b : Vec ℕ (suc k) → B k\n  e : B k\nabbrev f : (m : ℕ) → B m → ℕ\n\
            "{words}"
            "{words}"
            &format!(
            &format!(
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (AT_B, "elim v [ b (cons {n = zero} x nil) ↦ x ]", "m"),
            (AT_T, "elim v [ t (pr zero y) x ↦ y ]", "a"),
            (AT_VEC, "elim v [ cons {n = zero} x xs ↦ x ]", "m"),
            (BESIDE_LIST, "elim v [ cons {n = zero} x nil ↦ x ]", "m"),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            // (the case of `nil` is left out)
            // (the field is the inner `cons`'s)
            assert!(
            assert!(
            assert!(
            assert!(
            assert_eq!(kind, "IndexEquationNotSolved", "{elim}: {words}");
            assert_eq!(kind, "MissingCases", "{words}");
            assert_eq!(kind, "TypeMismatch", "{elim}: {words}");
            let (kind, words) = said(&format!("{VEC}{head} = {elim}\n"), "f", stack);
            let (kind, words) = said(&format!("{VEC}{rest}"), "f", stack);
            let (kind, words) = said(&src, "f", stack);
            let src = format!("{VEC}abbrev f : {signature}\nf m v = {elim}\n");
            stack,
            stack,
            words.starts_with(
            words.starts_with("cannot solve the index equation `suc m` = `a + b`")
        );
        );
        );
        );
        );
        // by clauses `m` is an argument, and is matched with the vector
        ] {
        ] {
        ] {
        admitted(
        admitted(
        assert!(
        assert!(
        assert!(by_clauses.errors.is_empty(), "{:?}", by_clauses.errors);
        assert!(d.errors.is_empty(), "{src}: {}: {:?}", d.name, d.errors);
        assert_eq!(kind, "IndexEquationNotSolved", "{words}");
        assert_eq!(kind, "MissingCases", "{words}");
        const AT_B: &str = "data B (k : ℕ) : Type 0 where\n  b : Vec ℕ (suc k) → B k\nabbrev f : (m : ℕ) → B m → ℕ\nf m v";
        const AT_T: &str = "data Pr : Type 0 where\n  pr : ℕ → ℕ → Pr\ndata T : Pr → Type 0 where\n  t : (q : Pr) → ℕ → T q\n\
        const AT_TWO: &str = "abbrev f : (m : ℕ) → Vec ℕ (suc (suc m)) → ℕ\nf m v";
        const AT_VEC: &str = "abbrev f : (m : ℕ) → Vec ℕ (suc m) → ℕ\nf m v";
        const BESIDE_LIST: &str = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\
        for (head, elim, decided) in [
        for (rest, case) in [
        for (signature, elim, equation) in [
        let (kind, words) = said(&src, "f", stack);
        let (kind, words) = said(src, "f", stack);
        let by_clauses = c.decls.iter().find(|d| d.name == "c").expect("declared");
        let c = check_file(src, stack);
        let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
        let src = format!(
        }
        }
        }
     data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n";
    (format!("{:?}", e.kind), words)
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
    for d in &c.decls {
    let c = check_file(src, stack);
    let c = check_file(src, stack);
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    let e = d.errors.first().expect("refused");
    let words = format!("{} {}", e.message.finding(), e.advice().unwrap_or_default());
    }
    })
    })
    })
    })
    })
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (Until the compiler of matches was rebuilt, these texts met a known limit of the old one: it could not always
//! An `elim` expression takes the variables of its context as they stand: nothing that is in scope where it stands is solved or taken apart.
//! is called missing. By clauses, with the variable an argument of the function, the same matches are admitted.
//! So a case's pattern cannot match a field that the scrutinee's indices tie to such a variable, and an index equation that only such a
//! tell a missing case from an impossible one, and said so. The file keeps its name, which those pages cite.)
//! variable could solve refuses the expression. Each is refused at its own place and for what it is, and only a case that the text could write
/// `t3` is impossible at `T (a + b) zero`, behind an equation that is stuck. No case is refuted past a stuck equation, so the expression is refused for that
/// A pattern that only an equation at the context's variable would allow or rule out: `nil` at `Vec ℕ m`, `zero = m`. The expression is refused for the
/// another field. In the second a name is a constructor of two types: `Vec`'s `cons` names `n` in an index, and `L`'s, which is the one matched, does not.
/// cases are, with a written motive too, and nothing is said of a missing case. The last text ties a component of a field to the context's `a`.
/// equation, in the first case that has one, written or left out. The refusal says what to write.
/// equation. By clauses, at a variable in the sum's place, the match is admitted.
/// Every declaration of `src` is admitted.
/// The first error of `name` in `src`: its kind, and its finding and advice together.
/// The index `suc m` ties the field `n` of `cons` to the context's `m`. A constructor's pattern on that field is refused at the pattern, whatever the other
/// Where the field is tied to nothing of the context, a case that is left out is missing, and the refusal shows it. In the first text the field is tied to
/// With a written motive no case is ruled out by an index, so every constructor has a case. The one that is left out is told before the patterns are read.
const VEC: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
fn a_case_hidden_behind_a_stuck_equation_is_told_so() {
fn a_case_that_is_left_out_is_missing() {
fn a_constructor_pattern_on_a_field_that_the_context_decides_is_refused_there() {
fn admitted(src: &str, stack: antt_terms::StackBudget) {
fn an_index_equation_at_a_variable_of_the_context_refuses_the_expression() {
fn said(src: &str, name: &str, stack: antt_terms::StackBudget) -> (String, String) {
fn with_a_written_motive_every_constructor_has_a_case() {
use antt_elab::session::check_file;
}
}
}
}
}
}
}
