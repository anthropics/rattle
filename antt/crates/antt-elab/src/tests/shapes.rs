// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts that are long in one way alone: four times the length takes less than six times the steps and bytes, and less than twelve times the time.

use super::growth::grows_less_than;
use crate::session::Status::{self, *};

const N: &str = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ i. a\n\n";

/// `text` for each number below `n`, which it names as `#`; `@` is the next number.
fn each(n: usize, text: &str) -> String {
    let one = |k: usize| (text.replace('#', &k.to_string())).replace('@', &(k + 1).to_string());
    (0..n).map(one).collect()
}

fn binders(n: usize, body: &str) -> String {
    format!(
        "{N}f : {}N\nf {}= {body}\n",
        "N → ".repeat(n),
        each(n, "x# ")
    )
}

fn dimensions(n: usize, body: &str) -> String {
    let all = each(n, "i# ");
    format!("{N}f : ({all}: 𝕀) → N [ ]\nf = λ {all}. {body}\n")
}

fn lets(n: usize, body: &str) -> String {
    let all = each(n, "  let x@ : N = suc x# in\n");
    format!("{N}f : N → N\nf x0 =\n{all}  {body}\n")
}

fn spine(n: usize, last: &str) -> String {
    let (arrows, args) = ("N → ".repeat(n + 1), "zero ".repeat(n));
    format!("{N}f : ({arrows}N) → N\nf g = g {args}{last}\n")
}

fn tuple(n: usize, part: &str, last: &str) -> String {
    format!(
        "{N}t : {}N\nt = ({}{last})\n",
        "N × ".repeat(n),
        part.repeat(n)
    )
}

fn record(n: usize, last: &str) -> String {
    let (fields, given) = (each(n, "  f# : N\n"), each(n, "f# = zero; "));
    format!(
        "{N}record R : Type 0 where\n{fields}  last : N\n\nr : R\nr = record {{ {given}last = {last} }}\n"
    )
