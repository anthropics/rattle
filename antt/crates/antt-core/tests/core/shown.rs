// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `--show` prints, whole.

use super::*;

const TEXT: &str = r#"data B : Type 0 where
  t : B
  f : B

data Is : B → Type 0 where
  yes : (b : B) → Is b

record R {α} (A : Type α) : Type α where
  it : A

symbol υ

low : B
low = t

mid : B
mid = low

sealed shut : Sub B [Υ υ ↦ mid]

axiom far : B

chain : Is mid
chain = the (B → Is mid) (λ x. yes mid) far

levels {α β} : (A : Type α) → R {α} A → Type β → A
levels = λ A r C. r.it

sub : Sub {} [Υ υ ↦ record {}]
sub = in_s (record {})

dead : Sub {} [⊥ ↦ f]
dead = in_s (record {})

kernels : (A : Type 0) → "Prim.Equiv" {0} A A → {}
kernels = λ A e. record {}

data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]

round : Sub {} [⊥ ↦ loop 0]
round = in_s (record {})

cases : Sub {} [⊥ ↦ elim B {0}]
cases = in_s (record {})

E : Type 1
E = (A : Type 0) → "Prim.Equiv" {0} A A → {}

below : E → {}
below = λ e. record {}

"Prim2.t" : {}
"Prim2.t" = record {}

built : (A : Type 0) → "Prim.⊥" → {}
built = λ A e. record {}
"#;

const B: &str = "data B : Type 0 where\n  t : B\n  f : B\n\n";
const IS: &str = "data Is : B → Type 0 where\n  yes : (b : B) → Is b\n\n";
const EQUIV: &str = "-- also mentioned, and defined by the kernel: \"Prim.Equiv\"\n";

#[test]
fn a_statement_comes_after_all_that_it_mentions() {
    let dir = Scratch::new("shown");
    let text = dir.put("t.core.antt", TEXT);
    let rests = |n: &str, axioms: &str| {
        format!(
            "-- it rests on {n}; items that took an answer from native code: 0; axioms: {axioms}\npassed\n"
        )
    };
    let record = "record R {α} (A : Type α) : Type α where\n  it : A\n\n";
    let chain = "low : B\nlow = t\n\nmid : B\nmid = low\n\n";
    let circle =
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]\n\n";
    let bottom = "-- built in\ndata \"Prim.⊥\" : Type 0 where\n\n";
    for (name, before, statement, (n, axioms)) in [
        (
            "chain",
            format!("{B}{IS}{chain}"),
            "chain : Is mid",
            ("5 other items", "far"),
        ),
        (
            "levels",
            record.into(),
            "levels {α β} : (A : Type α) → R {α} A → Type β → A",
            ("1 other item", "none"),
        ),
        (
            "sub",
            "symbol υ ≤ ⊤\n\n".into(),
            "sub : Sub {} [Υ υ ↦ record {}]",
            ("1 other item", "none"),
        ),
