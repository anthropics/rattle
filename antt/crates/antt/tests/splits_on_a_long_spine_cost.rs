// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Case splits that wait on a folded call do not copy its long spine.

use antt_elab::session::{Status, check_file};

/// The kernel's peak memory while it checks that 2 ^ `k` reads and writes of a tree end in `ends`; `None` if that is refused. Each split waits on a call (`flip k`).
fn peak(k: usize, ends: &str) -> Option<u64> {
    let text = format!(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  no yes : B

data T : Type 0 where
  leaf : B → T
  node : T → T → T

abbrev flip : B → B
flip no = yes
flip yes = no

abbrev get : T → B → B
get (leaf a) k = a
get (node l r) k = elim (flip k) [ no ↦ get l k | yes ↦ get r k ]

abbrev set : T → B → B → T
set (leaf a) k v = leaf v
set (node l r) k v = elim (flip k) [ no ↦ node (set l k v) r | yes ↦ node l (set r k v) ]
