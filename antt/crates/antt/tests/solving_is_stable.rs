// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Wrapping one side of an equation in what computes away (`mk (const zero y)` for `mk zero`) must
//! not change whether a declaration is admitted: `docs/elaborator/s5-metavariables.md` §5.3.
//! Reordering independent equations may, and a wrap can expose that: "Order and spelling" in
//! short. Linux only: `ulimit` and `timeout` bound each run.
#![cfg(target_os = "linux")]

mod common;

use std::process::Command;

const FAMILIES: usize = 60;

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

data P : ℕ → Type 0 where
  mk : (k : ℕ) → P k

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev const : {A B : Type 0} → A → B → A
const a b = a

abbrev H : ℕ → Type 0
H zero = ℕ
H (suc n) = Bool

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev toN : (k : ℕ) → H k → ℕ
toN zero x = x
toN (suc k) x = zero
";

/// A small generator of numbers, the same on every machine (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[derive(Clone)]
enum Let {
    /// `name : ty = value`
    Plain(String, String, String),
    /// `name : Eq ℕ a c = rfl`, or with `by_mk`, `name : P a = mk c`
    Equation {
        name: String,
        a: String,
        c: String,
        by_mk: bool,
    },
}

impl Let {
    fn written(&self) -> String {
        match self {
            Let::Plain(n, t, v) => format!("  let {n} : {t} = {v} in\n"),
            Let::Equation {
                name,
                a,
                c,
                by_mk: false,
            } => {
                format!("  let {name} : Eq ℕ {a} {c} = rfl in\n")
            }
            Let::Equation {
                name,
                a,
                c,
                by_mk: true,
            } => format!("  let {name} : P {a} = mk {c} in\n"),
        }
    }
}

fn numeral(v: u32) -> String {
    (0..v).fold("zero".to_string(), |n, _| format!("(suc {n})"))
}

/// A term of type ℕ over `env` (what may be named, with its value under the hidden solution), and
/// its value.
fn term(rng: &mut Rng, env: &[(String, u32)], depth: u32) -> (String, u32) {
    match rng.below(100) {
        0..=14 => ("zero".to_string(), 0),
        15..=21 => ("(suc zero)".to_string(), 1),
        c if c <= 71 || depth > 1 => env[rng.below(env.len())].clone(),
        72..=87 => {
            let (t, v) = term(rng, env, depth + 1);
            (format!("(suc {t})"), v + 1)
        }
        _ => {
            let ((t, v), (u, w)) = (term(rng, env, depth + 1), term(rng, env, depth + 1));
            (format!("(plus {t} {u})"), v + w)
        }
    }
}

/// A program that has a solution: values are drawn for its blanks, every equation is true under
/// them, and one gives a blank outright. Its terms `x : H b = zero` wait until `b` is known.
fn problem(rng: &mut Rng) -> Vec<Let> {
    let (mut lets, mut env, mut zeros) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..1 + rng.below(3) {
        let v = if i == 0 || rng.below(10) < 6 {
            0
        } else {
            1 + rng.below(2) as u32
        };
        lets.push(Let::Plain(
            format!("n{i}"),
            "ℕ".to_string(),
            "_".to_string(),
        ));
        env.push((format!("n{i}"), v));
        if v == 0 {
            zeros.push(format!("n{i}"));
        }
    }
    let blanks = env.clone();
    for j in 0..1 + rng.below(2) {
        // (`H b` is ℕ under the solution, so `zero : H b` is right)
        let b = zeros[rng.below(zeros.len())].clone();
        let (written, v) = if rng.below(10) < 3 {
            blanks[rng.below(blanks.len())].clone()
        } else {
            ("zero".to_string(), 0)
        };
        lets.push(Let::Plain(format!("x{j}"), format!("H {b}"), written));
        if rng.below(10) < 7 {
            lets.push(Let::Plain(
                format!("y{j}"),
                "ℕ".to_string(),
