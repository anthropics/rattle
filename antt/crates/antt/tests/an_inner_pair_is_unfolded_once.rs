// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two fields of calls that differ in an argument which the field does not read do not sink every attempt around them.

/// The steps of elaborating `t`. Its hypothesis is compared with a type in which `{d}` is open, behind `before` other arguments.
fn steps(before: usize) -> u64 {
    let (types, a) = ("ℕ → ".repeat(before), "a ".repeat(before));
    let xs: String = (0..before).map(|k| format!("x{k} ")).collect();
    let dear = |f: &str, y: &str| {
        format!(
            "abbrev {f}₀ : {types}ℕ → ℕ\n{f}₀ {xs}y = add big {y}\n\nabbrev {f} : {types}ℕ → ℕ\n{f} {xs}y = {f}₀ {xs}y\n\n"
        )
    };
    let of = |x: &str| {
        let first = format!("(pair a a a a a a a a {x}).0");
        format!("P (f {a}{first}) (g {a}{first})")
    };
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev twice : ℕ → ℕ
twice n = add n n

abbrev big : ℕ
big = twice (twice (twice (twice (twice (twice (twice (twice (twice (suc zero)))))))))
