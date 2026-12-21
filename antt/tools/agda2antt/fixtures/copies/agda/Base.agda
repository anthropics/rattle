



  false : Bool
  refl : x ≡ x
  suc  : ℕ → ℕ
  true  : Bool
  zero : ℕ
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- text does not depend on where Agda keeps its primitive modules.
-- The fixture's own naturals, booleans and equality: no builtin is used, so that the emitted
data _≡_ {A : Set} (x : A) : A → Set where
data Bool : Set where
data ℕ : Set where
module Base where
