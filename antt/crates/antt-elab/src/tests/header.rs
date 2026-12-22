


















            .replace("t : (u v w : ℕ)", "d9 : ℕ\nd9 = zero\n\nt : (u v w : ℕ)"),
        "\
        "\
        "{:?}",
        "{none} {two} {sixty}"
        .collect();
        .collect();
        .map(|d| format!("{d} : ℕ\n{d} = zero\n\n"))
        .map(|k| format!("let x{k} = dup x{} in ", k - 1))
        0 => String::new(),
        _ => format!("unfolding {}\n", names.join(" ")),
        a_list(3, 2, &|list| format!("unfold d9 in {list}"))
        admitted(&c).steps.elaboration
        admitted(&checked(src)).steps.elaboration
        body(list)
        let body = |_| format!("let f : 𝕀 → ℕ = λ i. {calls} in done");
        let c = checked(a_list(blanks, symbols, &|list| list));
        let calls = format!("{}u{}", "same (".repeat(blanks), ")".repeat(blanks));
        let same = "abbrev same : {A : Type 0} → A → A\nsame x = x\n\nt : (u";
        let src = a_list(0, symbols, &body).replace("t : (u", same);
        t.steps
        t.steps.elaboration + t.steps.kernel < 20_000,
        two.abs_diff(sixty) < 100 && sixty < 2 * none,
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration {name}"))
    )
    );
    );
    );
    );
    // (a step for each would be 1,160 more)
    admitted(&c);
    assert!(
    assert!(
    assert!(many < few + 100, "{many} {few}");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    format!(
    let (many, few) = (steps(40, 60) - steps(40, 2), steps(20, 60) - steps(20, 2));
    let [none, two, sixty] = [0, 2, 60].map(|symbols| steps(80, symbols) - steps(40, symbols));
    let c = checked(
    let c = checked(src);
    let definitions: String = (names.iter())
    let index = (0..entries).fold("nil".to_string(), |xs, _| format!("(cons zero {xs})"));
    let lets: String = (1..=40)
    let line = match symbols {
    let list = (0..entries).fold("done".to_string(), |l, _| format!("more (mk zero) ({l})"));
    let names: Vec<String> = (0..symbols).map(|s| format!("d{s}")).collect();
    let src = format!(
    let steps = |blanks, symbols| {
    let steps = |blanks: usize, symbols| {
    let t = admitted(&c);
    let t = decl(c, "t");
    super::with_large_stack(move |_| check_file(&src, antt_terms::StackBudget::UNLIMITED))
    t
    };
    };
    };
  cons : A → List A → List A
  done : All P nil
  mk : (n : ℕ) → Q n
  more : {{x : A}} {{xs : List A}} → P x → All P xs → All P (cons x xs)
  nil : List A
  suc : ℕ → ℕ
  tt : Unit
  zero : ℕ
"
",
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! its context has blanks of fifty-six arguments, and every use of a solved one goes through as many λs.
//! Of the symbols of its own `unfolding` line, a declaration's blanks are closed over the last alone (`meta::Header`; spec §5.2, §4.14).
//! With a proof binder for each symbol at the front of every blank's telescope, a proof with fifty symbols in force and six variables in
/// `t`, which is admitted.
/// A chain of shared solutions under a line. (Kovács's `pairTest`: each `dup`'s implicit is solved by `Pair` of the one before, twice.)
/// An `unfold … in` inside a body that has a line: the blanks made in the form have a binder for the form's symbol and one for the last of the
/// definitions, none of which unfolds another. `body` gets the list and gives `t`'s right-hand side.
/// line's, and what the form is lifted to is closed over all of them.
/// that each `more` leaves two arguments to be inferred; in a clause with a few parameters; under a line that names `symbols` abstract
/// The shape of a user's `-spec` proof: a list with one element for each function that a body calls, over an indexed family, so
/// Under a dimension too, a blank does not pay for each name on the line.
/// What a blank costs does not go with the number of names on the line.
abbrev dup {{ℓ}} : {{A : Type ℓ}} → A → Pair A A
abbrev Pair {{ℓ}} : Type ℓ → Type ℓ → Type (ℓ + 1)
d0 : Unit
d0 = tt
d1 : Unit
d1 = tt
data All {{A : Type 0}} (P : A → Type 0) : List A → Type 0 where
data List (A : Type 0) : Type 0 where
data Q : ℕ → Type 0 where
data Unit : Type 0 where
data ℕ : Type 0 where
dup a = λ P p. p a a
fn a_blank_costs_the_same_under_a_long_line_as_under_a_short_one() {
fn a_blank_under_a_dimension_costs_the_same_under_a_long_line_as_under_a_short_one() {
fn a_list(entries: usize, symbols: usize, body: &dyn Fn(String) -> String) -> String {
fn a_shared_solution_is_admitted_under_the_lines_symbols() {
fn admitted(c: &Checked) -> &DeclReport {
fn an_inner_unfolding_is_still_a_hypothesis() {
fn checked(src: String) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
Pair A B = (P : Type ℓ) → (A → B → P) → P
t : Unit
t = let x0 = tt in {lets}tt
unfolding d0 d1
use crate::session::{Checked, DeclReport, Status, check_file};
{definitions}t : (u v w : ℕ) → All Q {index}
{line}t u v w = {}
}
}
}
}
}
}
}
}
