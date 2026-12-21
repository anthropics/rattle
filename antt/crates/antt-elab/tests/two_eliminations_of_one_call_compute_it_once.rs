// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! With the attempts spent, two eliminations of one stuck call compute it once: the call is one node.
//!
//! The shape of a proof. More wrappers than a path has attempts pass on an argument that differs between the two sides and is never read, so
//! each attempt fails, and none is left at the bottom. There both sides match on `low w p`, at a closed `w` and a variable `p`. Each case of `low` calls it again.

use antt_elab::session::{Status, check_file};

/// How many wrappers stand round the call.
const WRAPPERS: usize = 68;

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Pos : Type 0 where
  one : Pos
  even odd : Pos → Pos

abbrev low : ℕ → Pos → ℕ
low zero p = zero
low (suc w) one = suc zero
low (suc w) (even p) = elim (low w p) [ zero ↦ zero | suc q ↦ suc (suc q) ]
low (suc w) (odd p) = elim (low w p) [ zero ↦ suc zero | suc q ↦ suc q ]

abbrev width : ℕ
width = WIDTH

abbrev w0 : ℕ → ℕ → Pos → ℕ
w0 c d p = elim (low width p) [ zero ↦ d | suc q ↦ q ]

";

/// The verdict on `w a zero p = w b d p` at the outermost wrapper `w`, and its steps.
/// `in_the_cube`: `low` takes two dimensions too, and one case swaps them.
fn checked(width: usize, d: &'static str, in_the_cube: bool) -> (Status, u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let number = format!("{}zero{}", "suc (".repeat(width), ")".repeat(width));
        let top = WRAPPERS;
        let wrappers: String = (1..=top)
            .map(|k| {
                format!(
                    "abbrev w{k} : ℕ → ℕ → Pos → ℕ\nw{k} c d p = w{} c d p\n\n",
                    k - 1
                )
            })
            .collect();
        let text = format!(
            "{}{wrappers}t : (a b : ℕ) (p : Pos) → Id ℕ (w{top} a zero p) (w{top} b {d} p)\nt a b p = refl\n",
            HEAD.replace("WIDTH", &number)
        );
        let text = match in_the_cube {
            true => (text.replace("low : ℕ → Pos", "low : ℕ → Pos → 𝕀 → 𝕀"))
                .replace(
                    " = zero\nlow (suc w) one",
                    " i j = zero\nlow (suc w) one i j",
                )
                .replace(
                    "(even p) = elim (low w p)",
                    "(even p) i j = elim (low w p i j)",
                )
                .replace(
                    "(odd p) = elim (low w p)",
                    "(odd p) i j = elim (low w p j i)",
