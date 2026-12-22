







    fst : A
    snd : B fst
  constructor _,_
  d7 : (k : ℕ) → D7 k (id k)
  diag : (k : ℕ) → Diag k k
  field
  suc  : ℕ → ℕ
  zero : ℕ
-- (src/uncurry.rs's unit test reads WithK.dump; README.md says how the dump is made. fixtures/slips
-- a constructor's field at two indices
-- a declared index that is a redex over a field that has taken its value
-- Copyright 2026 Anthropic PBC
-- deletes 'a = a'): the uncurrying pass must leave both with-functions as Agda has them.
-- is --without-K, where Agda itself refuses these clauses.)
-- SPDX-License-Identifier: Apache-2.0
-- Two shapes that Agda accepts only WITH K and that antt's clause compiler refuses (it never
... | u , d7 k = k
... | u , diag k = k
data D7 : ℕ → ℕ → Set where
data Diag : ℕ → ℕ → Set where
data ℕ : Set where
id : ℕ → ℕ
id x = x
infixr 4 _,_
module WithK where
open Σ′
record Σ′ (A : Set) (B : A → Set) : Set where
redex : {a : ℕ} → Σ′ ℕ (λ _ → D7 a a) → ℕ
redex w with w
twice : {a : ℕ} → Σ′ ℕ (λ _ → Diag a a) → ℕ
twice w with w
