







-- (r .snd))') keeps off the operator's name part as well
-- Copyright 2026 Anthropic PBC
-- pattern, r, r′, …. antt lets no variable be spelled like a name part of an operator in scope,
-- SPDX-License-Identifier: Apache-2.0
-- spread 3 3 1 1 = 7 , 5
-- the clause does not use the operator
-- the clause uses it
-- The converter calls a 'let' of its sharing pass (src/emit/share.rs), and its one binder for a record
-- the converter's own binder for a record pattern (elsewhere 'sw r = plus (r .fst) (plus (r .snd)
-- whether the clause uses that operator or not: beside an operator '_r_' both are r′
_r_ : ℕ → ℕ → ℕ
a r b = plus a (plus b b)
both : ℕ → ℕ → ℕ
both x y = let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus (plus p q) (plus q p)
both-it : both zero zero ≡ plus (plus (suc (suc (suc (suc (suc (suc (suc zero))))))) (suc (suc (suc (suc (suc zero)))))) (plus (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc (suc (suc (suc zero))))))))
both-it = refl
infixl 6 _r_
mixed : ℕ → ℕ → ℕ
mixed x y = let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in (p r q) r q
mixed-it : mixed zero zero ≡ plus (plus (suc (suc (suc (suc (suc (suc (suc zero))))))) (plus (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc (suc zero))))))) (plus (suc (suc (suc (suc (suc zero))))) (suc (suc (suc (suc (suc zero))))))
mixed-it = refl
module SharedCallOp where
open import Base
open import SharedCall using (Σ′; _,_; plus; spread)
open Σ′
sw (a , b) = plus a (plus b b)
sw : Σ′ ℕ (λ _ → ℕ) → ℕ
sw-it : sw (suc zero , suc (suc zero)) ≡ ((suc zero) r (suc (suc zero)))
sw-it = refl
