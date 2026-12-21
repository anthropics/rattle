-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 'refl' inside a declared record's pair pattern in a WHERE-HELPER (not under a 'with'): antt's
-- records have no constructor patterns, and 'refl' must refine the helper's own arguments, so
-- where nothing outside a where-helper's own clause can use it, the converter gives the helper the
-- pair's components as separate arguments, exactly as it does a with-function (src/uncurry.rs;
-- RecordRefl is the with-function's module). Every value below tells exchanged or dropped
-- components apart.
module RecordReflWhere where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

-- a NAME for the non-dependent pair, as libraries have it: the helper's type shows it, not Σ′
infixr 2 _×′_
_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

one two three : ℕ
one   = suc zero
two   = suc one
three = suc two

-- unary numbers want small weights: 4a + 2b + c
w421 : ℕ → ℕ → ℕ → ℕ
w421 a b c = plus (dbl (dbl a)) (plus (dbl b) c)

-- (1) the plain shape, parent NOT recursive (the helper stays a top-level definition): three
-- components of one type at different depths, the equations with the helper's OWN arguments X, Y
-- on the equality's parameter side ('X ≡ dbl x'), which Agda
-- shows as dot patterns BESIDE the pair pattern
pick : (k : ℕ) → ℕ
pick k = go (dbl one) (suc two) (one , two , three , refl , refl)
  where
  go : (X Y : ℕ) → Σ′ ℕ (λ x → Σ′ ℕ (λ y → ℕ ×′ (X ≡ dbl x) ×′ (Y ≡ suc y))) → ℕ
  go ._ ._ (x , y , z , refl , refl) = plus k (w421 x y z)

-- 0 + 4·1 + 2·2 + 3 = 11; x and y exchanged would give 13, y and z 12, x and z 17
pick-it : pick zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
pick-it = refl

-- (2) a pair whose FIRST component is itself a pair bound whole (a variable of record type inside
-- the pattern), and a let in the type
