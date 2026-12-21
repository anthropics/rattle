-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The same call several times in one right-hand side (src/emit/share.rs): Agda's own term has the
-- copies (it puts a call in place of every use of a destructuring 'let'), and the converter
-- prints the call once, bound by antt's 'let'
module SharedCall where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- a function whose result is a pair, called with arguments long enough to be worth a name
spread : ℕ → ℕ → ℕ → ℕ → Σ′ ℕ (λ _ → ℕ)
spread a b c d = plus a (plus b c) , plus d (plus c b)

-- (a) the call's result is taken apart by a 'let': four uses, four copies in Agda's term
both : ℕ → ℕ → ℕ
both x y = let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x)) in plus (plus p q) (plus q p)

both-it : both zero zero ≡ plus (plus (plus (suc (suc (suc zero))) (plus (suc (suc (suc zero))) (suc zero))) (plus (suc zero) (plus (suc zero) (suc (suc (suc zero)))))) (plus (plus (suc zero) (plus (suc zero) (suc (suc (suc zero))))) (plus (suc (suc (suc zero))) (plus (suc (suc (suc zero))) (suc zero))))
both-it = refl

-- (b) a RECURSIVE call taken apart: the structural call stands under the 'let' and is still one
walk : ℕ → ℕ → ℕ → Σ′ ℕ (λ _ → ℕ)
walk zero    a b = a , b
walk (suc n) a b = let (p , q) = walk n (plus a (suc (suc (suc b)))) (plus b (suc (suc (suc a)))) in plus p q , plus q p

walk-it : fst (walk (suc zero) zero zero) ≡ plus (suc (suc (suc zero))) (suc (suc (suc zero)))
walk-it = refl

