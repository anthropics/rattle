



















    fst : A
    snd : B fst
  constructor _,_
  entries : (X : ℕ) → Σ′ ℕ (λ x → X ≡ dbl x) → ℕ
  entries X (x , e) = entry X (suc (suc x)) (x , suc x , e , refl)
  entry ._ ._ (x , y , refl , refl) = plus (count l (suc x)) (dbl (count r y))
  entry : (X Y : ℕ) → Σ′ ℕ (λ x → Σ′ ℕ (λ y → (X ≡ dbl x) ×′ (Y ≡ suc y))) → ℕ
  field
  go ._ (p , refl) = plus k (plus (dbl (fst p)) (snd p))
  go ._ ._ (x , y , z , refl , refl) = plus k (w421 x y z)
  go : (X : ℕ) → Σ′ (ℕ ×′ ℕ) (λ p → let j = plus (fst p) (snd p) in X ≡ j) → ℕ
  go : (X Y : ℕ) → Σ′ ℕ (λ x → Σ′ ℕ (λ y → ℕ ×′ (X ≡ dbl x) ×′ (Y ≡ suc y))) → ℕ
  lf   : ℕ → T
  node : T → T → T
  sect ._ (x , refl) = plus k (dbl x)
  sect : (X : ℕ) → Σ′ ℕ (λ x → X ≡ plus k x) → ℕ
  where
  where
  where
-- 'refl' inside a declared record's pair pattern in a WHERE-HELPER (not under a 'with'): antt's
-- 'where' and the clause names the hypotheses), and a SIBLING is the helper's only caller
-- ('RecordReflWhere._.sect') and lifts over the section's parameter as it lifts a helper over its
-- (1) the plain shape, parent NOT recursive (the helper stays a top-level definition): three
-- (2) a pair whose FIRST component is itself a pair bound whole (a variable of record type inside
-- (3) the helper calls its parent BACK (a reference cycle: the helper goes under the clause's
-- (4) a definition of an anonymous 'module _' section, which Agda names like a where-helper
-- (5) RecordRefl's with-function with the equality the other way round: the function's own
-- 0 + 2·1 + 2 = 4; the components of p exchanged would give 5
-- 0 + 4·1 + 2·2 + 3 = 11; x and y exchanged would give 13, y and z 12, x and z 17
-- 2 + 2·1 = 4
-- a = 1, so x = 1 and y = 2; l = lf 1, r = lf 2: count l 2 + 2 · count r 2 = 4 + 2 · 6 = 16;
-- a NAME for the non-dependent pair, as libraries have it: the helper's type shows it, not Σ′
-- argument y on the equality's PARAMETER side, 'y ≡ dbl x'
-- clause's variables. Its one user passes its own variable first, so nothing in the dump tells it
-- components apart.
-- components of one type at different depths, the equations with the helper's OWN arguments X, Y
-- Copyright 2026 Anthropic PBC
-- from a where-helper, and it is taken for one (the converter's report names it)
-- l and r exchanged give 6 + 2 · 4 = 14, x and y exchanged count l 3 + 2 · count r 1 = 5 + 10 = 15
-- on the equality's parameter side ('X ≡ dbl x'), which Agda
-- pair's components as separate arguments, exactly as it does a with-function (src/uncurry.rs;
-- RecordRefl is the with-function's module). Every value below tells exchanged or dropped
-- records have no constructor patterns, and 'refl' must refine the helper's own arguments, so
-- shows as dot patterns BESIDE the pair pattern
-- SPDX-License-Identifier: Apache-2.0
-- the pattern), and a let in the type
-- unary numbers want small weights: 4a + 2b + c
-- where nothing outside a where-helper's own clause can use it, the converter gives the helper the
-- y = 4: u = 2, p = 1: 2·2 + 1 = 5; u and p exchanged would not type-check, dropped p gives 4
... | u , p , refl = plus (dbl u) p
_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)
both : ℕ → ℕ
both k = go (plus one two) ((one , two) , refl)
both-it : both zero ≡ suc (suc (suc (suc zero)))
both-it = refl
count (lf v)     a = plus (dbl v) a
count (node l r) a = entries (dbl a) (a , refl)
count : T → ℕ → ℕ
count-it : count (node (lf one) (lf two)) one ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
count-it = refl
data T : Set where
dbl : ℕ → ℕ
dbl n = plus n n
halfF : {y : ℕ} → InvF y → ℕ
halfF w with w
halfF-it : halfF {dbl two} (two , one , refl) ≡ suc (suc (suc (suc (suc zero))))
halfF-it = refl
infixr 2 _×′_
infixr 4 _,_
InvF : ℕ → Set
InvF y = Σ′ ℕ (λ x → Σ′ ℕ (λ _ → y ≡ dbl x))
module _ (k : ℕ) where
module RecordReflWhere where
one   = suc zero
one two three : ℕ
open import Base
open Σ′
pick : (k : ℕ) → ℕ
pick k = go (dbl one) (suc two) (one , two , three , refl , refl)
pick-it : pick zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
pick-it = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
record Σ′ (A : Set) (B : A → Set) : Set where
three = suc two
two   = suc one
uses-sect : ℕ → ℕ
uses-sect k = sect k (plus k one) (one , refl)
uses-sect-it : uses-sect two ≡ suc (suc (suc (suc zero)))
uses-sect-it = refl
w421 : ℕ → ℕ → ℕ → ℕ
w421 a b c = plus (dbl (dbl a)) (plus (dbl b) c)
