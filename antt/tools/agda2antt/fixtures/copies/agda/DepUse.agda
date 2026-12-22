






-- Applied at a λ that the copies' types apply: Agda shows them β-reduced.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
maps : (Sig → ℕ) → ℕ
maps f = f s
module DepUse where
open import Base
open import DepParam ℕ (λ n → n ≡ n)
p0 : Pointed zero zero
p0 = pt
s : Sig
s = zero , refl
tr : Tree
tr = node zero refl leaf
use : maps Sig.fst ≡ zero
use = refl
