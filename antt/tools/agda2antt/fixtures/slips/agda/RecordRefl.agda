-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 'refl' inside a declared record's pair pattern under a 'with': antt's records have no
-- constructor patterns, and 'refl' must refine the clause, so the converter gives the
-- with-function the pair's components as separate arguments (src/uncurry.rs).
module RecordRefl where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

-- a pair of a number, a second number and a proof that the double of the first is y
Inv : ℕ → Set
Inv y = Σ′ ℕ (λ x → Σ′ ℕ (λ _ → double x ≡ y))

inv-zero : Inv zero
inv-zero = zero , zero , refl

inv-two : Inv (suc (suc zero))
inv-two = suc zero , zero , refl
