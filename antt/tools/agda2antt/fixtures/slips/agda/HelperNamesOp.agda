-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNamesOp where
open import Base

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)

record Rec (f : ℕ → ℕ) : Set where
