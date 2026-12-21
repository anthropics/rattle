// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A chain of `then`, each with a blank for the rest of the program. The blank is split by fields, and six fields name
//! the next blank. That blank is compared with the written program once, if the record of judgments finds the pair again.

use antt_elab::session::{Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record S : Type 0 where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  unread : ℕ

data Res (A : Type 0) : Type 0 where
  ok : A → Res A
  bad : Res A

data Small : ℕ → Type 0 where
  small : Small zero

abbrev M : Type 0 → Type 0
M A = S → Res A × S

abbrev ret : {A : Type 0} → A → M A
ret a s = (ok a, s)

abbrev bind_res : {A B : Type 0} → Res A → (A → M B) → M B
bind_res (ok a) g t = g a t
bind_res bad g t = (bad, t)

abbrev bind : {A B : Type 0} → M A → (A → M B) → M B
bind r g s = bind_res (r s).0 g (r s).1

abbrev Fits : S → Type 0
Fits s = Small s.f0 × Small s.f1 × Small s.f2 × Small s.f3 × Small s.f4 × Small s.f5

abbrev Good : {A : Type 0} → M A → Type 0
Good r = (s : S) → Fits s → Fits (r s).1

then : {A B : Type 0} (r : S → Res A × S) (g : A → S → Res B × S) → Good r → ((a : A) → Good (g a)) → Good (bind r g)
then {A} {B} r g x y s h = by (r s).0 (r s).1 (x s h)
  where
    by : (o : Res A) (t : S) → Fits t → Fits (bind_res o g t).1
    by (ok a) t k = y a t k
    by bad t k = k

";

/// The steps of elaboration and of the kernel for `links` rules over a step whose result has type `result`.
fn steps(result: &str, links: usize) -> [u64; 2] {
    let close = ")".repeat(links);
    let program = format!("{}ret zero{close}", "bind step (λ _. ".repeat(links));
    let proof = format!(
        "{}ret_good ℕ zero{close}",
        "then step _ step_good (λ _. ".repeat(links)
    );
    let text = format!(
