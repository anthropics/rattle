-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The converter calls a 'let' of its sharing pass (src/emit/share.rs), and its one binder for a record
-- pattern, r, r′, …. antt lets no variable be spelled like a name part of an operator in scope,
-- whether the clause uses that operator or not: beside an operator '_r_' both are r′
module SharedCallOp where
open import Base
open import SharedCall using (Σ′; _,_; plus; spread)
open Σ′

infixl 6 _r_
_r_ : ℕ → ℕ → ℕ
a r b = plus a (plus b b)

-- the clause does not use the operator
both : ℕ → ℕ → ℕ
both x y = let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus (plus p q) (plus q p)

