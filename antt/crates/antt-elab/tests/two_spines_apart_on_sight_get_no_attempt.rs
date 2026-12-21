// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two calls of one definition whose spines are apart on sight get no attempt on their arguments.
//!
//! The text is the cut of a shape that a borrow checker printed. A state is a list of cells, read by `rd` and
//! written by `wr`. Each level binds a `γ`, writes it into one field of cell 2 and into another field of cell 3, and asks that the
//! two fields agree, which `refl` proves. A `let` names each state, so the proof's term grows with its levels.
//!
//! `refl` has `(rd 2 w).due` compared with `(rd 3 w).name`. Unfolded a little, those are `(hd (tl (tl w))).due` and
//! `(hd (tl (tl (tl w)))).name`: one head, so conversion tries the two spines. Walked from the left, that compares `tl (tl w)` with
//! `tl (tl (tl w))`, which descends through every state down to the first before it fails; and only then are `.due` and `.name` seen
//! to differ. So each level cost as much as all the levels before it.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Unit : Type 0 where
  tt : Unit

record Cell : Type 0 where
  due : ℕ
  name : ℕ

data St : Type 0 where
  [] : St
  ◌∷◌ : Cell → St → St

infixr 5 ◌∷◌
infix 4 ◌≡◌

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ i. x

abbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

abbrev hd : St → Cell
hd [] = record { due = zero ; name = zero }
hd (x ∷ xs) = x

abbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

abbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
