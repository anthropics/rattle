// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Of the symbols of its own `unfolding` line, a declaration's blanks are closed over the last alone (`meta::Header`; spec §5.2, §4.14).
//!
//! With a proof binder for each symbol at the front of every blank's telescope, a proof with fifty symbols in force and six variables in
//! its context has blanks of fifty-six arguments, and every use of a solved one goes through as many λs.

use crate::session::{Checked, DeclReport, Status, check_file};

fn checked(src: String) -> Checked {
    super::with_large_stack(move |_| check_file(&src, antt_terms::StackBudget::UNLIMITED))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration {name}"))
}

/// `t`, which is admitted.
fn admitted(c: &Checked) -> &DeclReport {
    let t = decl(c, "t");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    t
}

/// The shape of a user's `-spec` proof: a list with one element for each function that a body calls, over an indexed family, so
/// that each `more` leaves two arguments to be inferred; in a clause with a few parameters; under a line that names `symbols` abstract
/// definitions, none of which unfolds another. `body` gets the list and gives `t`'s right-hand side.
fn a_list(entries: usize, symbols: usize, body: &dyn Fn(String) -> String) -> String {
    let names: Vec<String> = (0..symbols).map(|s| format!("d{s}")).collect();
    let definitions: String = (names.iter())
        .map(|d| format!("{d} : ℕ\n{d} = zero\n\n"))
        .collect();
    let line = match symbols {
        0 => String::new(),
        _ => format!("unfolding {}\n", names.join(" ")),
    };
    let index = (0..entries).fold("nil".to_string(), |xs, _| format!("(cons zero {xs})"));
    let list = (0..entries).fold("done".to_string(), |l, _| format!("more (mk zero) ({l})"));
    format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

data All {{A : Type 0}} (P : A → Type 0) : List A → Type 0 where
  done : All P nil
  more : {{x : A}} {{xs : List A}} → P x → All P xs → All P (cons x xs)

data Q : ℕ → Type 0 where
  mk : (n : ℕ) → Q n

{definitions}t : (u v w : ℕ) → All Q {index}
{line}t u v w = {}
",
        body(list)
    )
}

/// What a blank costs does not go with the number of names on the line.
#[test]
fn a_blank_costs_the_same_under_a_long_line_as_under_a_short_one() {
    let steps = |blanks, symbols| {
        let c = checked(a_list(blanks, symbols, &|list| list));
        admitted(&c).steps.elaboration
    };
