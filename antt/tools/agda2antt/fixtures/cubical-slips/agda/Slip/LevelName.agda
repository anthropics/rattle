









  fzero : {n : ℕ} → Fin (suc n)
-- a binder inside an earlier binder's type, used in its codomain
-- A term variable bound BEFORE a level of the same name: Agda lets the later binder shadow the
-- an earlier binder's type ('f5').
-- Copyright 2026 Anthropic PBC
-- earlier ('(j : ℕ) {j : Level}'). antt
-- here'). So a term variable keeps off every level parameter
-- of its signature: the binder ('f'), the clause's own name for it ('g2'), and a binder inside
-- SPDX-License-Identifier: Apache-2.0
-- term variable be spelled like a level parameter in scope ('Scope: `j` is a level parameter
-- the CLAUSE names the variable j; the signature does not
-- the term variable is used after the level is bound: the clause names it too
-- writes every level parameter in front of the binders ('f {j} : (j : Nat) → …') and lets no
data Fin : ℕ → Type where
f : (j : ℕ) {j : Level} (A : Type j) → A → A
f _ A a = a
f5 : (A : (j : ℕ) → Fin j → Type) {j : Level} (B : Type j) → B → B
f5 A B b = b
g : (j : ℕ) {j : Level} (A : Type j) → A → ℕ
g n A a = n
g2 : (n : ℕ) {j : Level} (A : Type j) → A → ℕ
g2 j A a = j
module Slip.LevelName where
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Cubical.Foundations.Prelude
use : ℕ
use = f zero ℕ (suc zero)
use-g2 : g2 (suc zero) ℕ zero ≡ suc zero
use-g2 = refl
use-it : use ≡ suc zero
use-it = refl
{-# OPTIONS --cubical --guardedness #-}
