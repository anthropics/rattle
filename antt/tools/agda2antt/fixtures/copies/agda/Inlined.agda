







  wrap : A → Wrap A
-- Copyright 2026 Anthropic PBC
-- Functions with an INLINE pragma whose bodies look like what Agda elaborates the name of a function
-- it treats like a field to. They are ordinary functions and stay as written.
-- SPDX-License-Identifier: Apache-2.0
data Wrap (A : Set) : Set where
f : ℕ → (y : Wrap ℕ) → (c : Wrap ℕ) → ℕ
f n = λ y c → unw c
f-is : f zero (wrap zero) (wrap (suc zero)) ≡ suc zero
f-is = refl
h : ℕ → (y : ℕ) → Wrap ℕ → ℕ
h n = λ y → unw
h-is : h zero zero (wrap (suc zero)) ≡ suc zero
h-is = refl
module Inlined where
open import Base
unw (wrap x) = x
unw : {A : Set} → Wrap A → A
{-# INLINE f #-}
{-# INLINE h #-}
