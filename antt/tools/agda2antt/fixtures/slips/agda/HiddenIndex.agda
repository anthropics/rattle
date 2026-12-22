






  leaf : Shape zero
  node : {n : ℕ} → Shape n → Shape (suc n)
  same-leaf : Same leaf leaf
  same-node : ∀ {n} {s t : Shape n} → Same s t → Same (node s) (node t)
-- a data type is an explicit binder (x : I) → or a plain I →'). Every index of a data type is written explicit, in the declaration and at
-- A data type whose first INDEX is hidden: 'data Same : ∀ {n} → Shape n → Shape n → Set'.
-- antt's data types have hidden parameters and no hidden indices ('NotYetSupported: an index of
-- Copyright 2026 Anthropic PBC
-- every use, which is printed from the same signature: 'data Same : (n : ℕ) → …', 'Same n s s'.
-- SPDX-License-Identifier: Apache-2.0
-- the index given by name at a use, and a match that refines it
data Same : ∀ {n} → Shape n → Shape n → Set where
data Shape : ℕ → Set where
depth (same-node p) = suc (depth p)
depth : ∀ {n} {s t : Shape n} → Same {n} s t → ℕ
depth same-leaf = zero
depth-it : depth (same-refl (node (node leaf))) ≡ suc (suc zero)
depth-it = refl
module HiddenIndex where
open import Base
same-refl (node s) = same-node (same-refl s)
same-refl : ∀ {n} (s : Shape n) → Same s s
same-refl leaf = same-leaf
