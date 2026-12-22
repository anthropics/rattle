














            grows_less_than(6, [$small, 4 * $small], $want as Status, text);
            let text: fn(usize) -> String = $text;
        "N × ".repeat(n),
        "N → ".repeat(n),
        "{N}f : {}N\nf {}= {body}\n",
        "{N}record R : Type 0 where\n{fields}  last : N\n\nr : R\nr = record {{ {given}last = {last} }}\n"
        "{N}t : {}N\nt = ({}{last})\n",
        $(#[test]
        each(n, "x# ")
        fn $name() {
        part.repeat(n)
        })*
    ($($name:ident: $small:literal, $want:ident, $text:expr;)*) => {
    (0..n).map(one).collect()
    )
    )
    )
    a_blank_under_lets: 5_000, Unsolved, |n| lets(n, "_");
    a_chain_of_lets: 5_000, Admitted, |n| lets(n, &format!("x{n}"));
    a_hole_under_dimension_binders: 2_000, HasHoles, |n| dimensions(n, "?");
    abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ i. a\n\n";
    abbreviations_that_unfold_in_turn: 1_000, Admitted, |n| format!("{N}{PATH}abbrev f0 : N\nf0 = zero\n{}t : f{n} ≡ zero\nt = refl\n", each(n, "abbrev f@ : N\nf@ = f#\n"));
    arguments: 5_000, Admitted, |n| spine(n, "zero");
    arguments_and_a_wrong_one: 5_000, Rejected, |n| spine(n, "g");
    clause_binders: 5_000, Admitted, |n| binders(n, "x0");
    components: 5_000, Admitted, |n| tuple(n, "zero, ", "zero");
    components_and_a_wrong_one: 5_000, Rejected, |n| tuple(n, "zero, ", "Type 0");
    constructor_calls: 5_000, Admitted, |n| format!("{N}t : N\nt = {}\n", successors(n));
    declarations: 1_000, Admitted, |n| format!("{N}f0 : N\nf0 = zero\n{}", each(n, "f@ : N\nf@ = suc f#\n"));
    dimension_arguments: 5_000, Admitted, |n| format!("{N}f : (({}: 𝕀) → N [ ]) → N\nf g = g {}\n", each(n, "i# "), "0 ".repeat(n));
    dimension_binders: 5_000, Admitted, |n| dimensions(n, "zero");
    disjuncts: 5_000, Admitted, |n| format!("{N}f : (i : 𝕀) → N [ ]\nf = λ i. hcom 0 1 zero [ {}i = 0 ↦ j. zero ]\n", "i = 0 ∨ ".repeat(n));
    fields: 2_000, Admitted, |n| record(n, "zero");
    fields_and_a_wrong_one: 2_000, Rejected, |n| record(n, "Type 0");
    format!(
    format!(
    format!(
    format!("{N}f : ({all}: 𝕀) → N [ ]\nf = λ {all}. {body}\n")
    format!("{N}f : ({arrows}N) → N\nf g = g {args}{last}\n")
    format!("{N}f : N → N\nf x0 =\n{all}  {body}\n")
    format!("{N}t : N → N\nt x = g0\n  where\n{all}    h : N\n    h = {last}\n")
    format!("{N}{PATH}t : N\nt =\n{all}  zero\n")
    format!("{}zero{}", "suc (".repeat(n), ")".repeat(n))
    lambdas: 5_000, Admitted, |n| format!("{N}f : {}N\nf = λ {}. x0\n", "N → ".repeat(n), each(n, "x# "));
    let (arrows, args) = ("N → ".repeat(n + 1), "zero ".repeat(n));
    let (fields, given) = (each(n, "  f# : N\n"), each(n, "f# = zero; "));
    let all = each(n, "    g# : N\n    g# = x\n");
    let all = each(n, "  let x@ : N = suc x# in\n");
    let all = each(n, "i# ");
    let all = each(n, &format!("  let x# : N = _ in{told}\n"));
    let one = |k: usize| (text.replace('#', &k.to_string())).replace('@', &(k + 1).to_string());
    level_parameters: 1_000, Admitted, |n| format!("abbrev f {{{}}} : Type ({1}0) → Type ({1}0)\nf A = A\n", each(n, "l# "), each(n, "l# ⊔ "));
    named_implicit_arguments: 2_000, Admitted, |n| format!("{N}f : {}N\nf = zero\n\ng : N\ng = f {}\n", each(n, "{a# : N} → "), each(n, "{a# = zero} "));
    open_blanks: 500, Unsolved, |n| blanks(n, "");
    parameters_of_a_block: 2_000, Admitted, |n| format!("{N}mod _ {}where\n  g : N\n  g = a0\n", each(n, "(a# : N) "));
    parameters_of_a_data_type: 1_000, Admitted, |n| format!("{N}data D {}: Type 0 where\n  d : D {}\n", each(n, "(a# : N) "), each(n, "a# "));
    refused_declarations: 250, Rejected, |n| format!("{N}{}", each(n, "f# : N\nf# = Type 0\n"));
    solved_blanks: 3_000, Admitted, |n| blanks(n, " let e# : x# ≡ zero = refl in");
    two_numbers_that_differ: 5_000, Rejected, |n| format!("{N}{PATH}t : {} ≡ {}\nt = refl\n", successors(n), successors(n + 1));
    where_functions: 1_000, Admitted, |n| helpers(n, "x");
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Texts that are long in one way alone: four times the length takes less than six times the steps and bytes, and less than twelve times the time.
/// `text` for each number below `n`, which it names as `#`; `@` is the next number.
const N: &str = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
fn binders(n: usize, body: &str) -> String {
fn blanks(n: usize, told: &str) -> String {
fn dimensions(n: usize, body: &str) -> String {
fn each(n: usize, text: &str) -> String {
fn helpers(n: usize, last: &str) -> String {
fn lets(n: usize, body: &str) -> String {
fn record(n: usize, last: &str) -> String {
fn spine(n: usize, last: &str) -> String {
fn successors(n: usize) -> String {
fn tuple(n: usize, part: &str, last: &str) -> String {
in_line! {
macro_rules! in_line {
use crate::session::Status::{self, *};
use super::growth::grows_less_than;
}
}
}
}
}
}
}
}
}
}
}
}
