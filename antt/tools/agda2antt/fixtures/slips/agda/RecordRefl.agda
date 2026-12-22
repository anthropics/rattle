












    fst : A
    snd : B fst
  constructor _,_
  field
  just    : A → Maybe A
  nothing : Maybe A
-- 'refl' inside a declared record's pair pattern under a 'with': antt's records have no
-- a pair of a number, a second number and a proof that the double of the first is y
-- constructor patterns, and 'refl' must refine the clause, so the converter gives the
-- Copyright 2026 Anthropic PBC
-- sides, down to variables: 'refl' against 'just v ≡ just y' (an equality has one constructor,
-- so no other case is left to refute, and 'just' belongs to a data type without indices)
-- SPDX-License-Identifier: Apache-2.0
-- the matched component's index is not a variable but unfolds, by the same constructor on both
-- the same with a goal that depends on y, which 'refl' refines to 'double u'
-- the shape: a 'with' on a pair, and 'refl' inside the pair pattern; the result is a number
-- with-function the pair's components as separate arguments (src/uncurry.rs).
... | u , p , refl = refl
... | u , p , refl = u
... | u , refl = refl
again : {y : ℕ} (w : Inv y) → double (half w) ≡ y
again w with w
data Maybe (A : Set) : Set where
double (suc n) = suc (suc (double n))
double : ℕ → ℕ
double zero    = zero
half : {y : ℕ} → Inv y → ℕ
half w with w
half-it : half inv-two ≡ suc zero
half-it = refl
infixr 4 _,_
Inv : ℕ → Set
Inv y = Σ′ ℕ (λ x → Σ′ ℕ (λ _ → double x ≡ y))
inv-two : Inv (suc (suc zero))
inv-two = suc zero , zero , refl
inv-zero : Inv zero
inv-zero = zero , zero , refl
module RecordRefl where
open import Base
open Σ′
Pre : ℕ → ℕ → Set
Pre v y = Σ′ ℕ (λ _ → just v ≡ just y)
record Σ′ (A : Set) (B : A → Set) : Set where
unjust : {v y : ℕ} → Pre v y → v ≡ y
unjust w with w
unjust-it : unjust {suc zero} {suc zero} (zero , refl) ≡ refl
unjust-it = refl
