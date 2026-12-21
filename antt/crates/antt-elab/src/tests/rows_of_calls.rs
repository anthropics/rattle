// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is told of the calls of a `first_of`: which gave the term (s7 §7.1), and which gave up.

use crate::session::{DeclReport, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  t : B
  f : B

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))))

abbrev spin : ℕ → ℕ
spin zero = suc zero
spin (suc n) = spin n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q (suc n)

q-suc : (n : ℕ) → Q (suc n)
q-suc n = q n

abbrev mixed : B → ℕ
mixed t = spin many
mixed f = suc zero

";

const FAILS: &str = "search only q-suc steps 200000";

fn of_it<T: Send + 'static>(decls: &str, look: fn(&DeclReport) -> T) -> T {
    let src = format!("{HEAD}{decls}");
    super::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        look((c.decls.iter().find(|d| d.name == "it")).expect("declared"))
    })
}

#[test]
fn the_report_says_which_calls_gave_the_term() {
    let gave = |d: &DeclReport| {
        let calls = d.spent.iter().flat_map(|it| &it.tactic_calls);
        Vec::from_iter(calls.map(|it| (it.tactic.clone(), it.gave_the_term)))
    };
    let row = format!("first_of ({FAILS}, assumption)");
    let once = format!("it : Q (spin many) → Q (spin many)\nit h = {row}\n");
    let both = |first| [("search".into(), first), ("assumption".into(), true)];
    assert_eq!(of_it(&once, gave), both(false));
    // (the row serves two cases, and its first call one of them)
    let twice = format!(
        "it : (a b : B) → Q (mixed b) → Q (mixed b)\nit t t k = k\nit f f k = k\nit a b k = {row}\n"
    );
    assert_eq!(of_it(&twice, gave), both(true));
}

#[test]
fn a_refusal_tells_of_the_other_calls_that_gave_up() {
    let lines = |row: &str| {
        of_it(&format!("it : Q (spin many)\nit = {row}\n"), |d| {
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            let all = said
                .lines()
                .filter_map(|it| it.strip_prefix("also tried: "));
            Vec::from_iter(all.map(str::to_string))
        })
    };
    let line = |call| format!("`{call}` stopped at a limit of its own; call it alone to see which");
    let in_a_list = "assumption only (let p : Q zero = assumption in p)";
    // (after the call that is told, before it, in a row inside, before a call in a list, and with a blank in a list)
    for row in [
        format!("first_of (assumption, {FAILS})"),
        format!("first_of ({FAILS}, rw q-suc)"),
