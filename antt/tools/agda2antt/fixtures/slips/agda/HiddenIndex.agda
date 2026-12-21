-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type whose first INDEX is hidden: 'data Same : ∀ {n} → Shape n → Shape n → Set'.
-- antt's data types have hidden parameters and no hidden indices ('NotYetSupported: an index of
-- a data type is an explicit binder (x : I) → or a plain I →'). Every index of a data type is written explicit, in the declaration and at
-- every use, which is printed from the same signature: 'data Same : (n : ℕ) → …', 'Same n s s'.
module HiddenIndex where

open import Base

data Shape : ℕ → Set where
  leaf : Shape zero
  node : {n : ℕ} → Shape n → Shape (suc n)

