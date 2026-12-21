





  go : ℕ → L
  go x = app (g1 l x) (g1 r a)
  where
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
... | cons x xs = refl
... | false = refl
... | nil = refl
... | true = refl
cong′ : (f : L → L) {x y : L} → x ≡ y → f x ≡ f y
cong′ f refl = refl
g1 (lf v) a = cons v (cons a nil)
g1 (node l r) a = go (suc a)
g1 : T → ℕ → L
g1-a : g1 tC n1 ≡ (cons (suc zero) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc zero)))) (cons (suc (suc (suc zero))) (cons (suc (suc (suc (suc (suc zero))))) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc zero)) (cons (suc (suc (suc zero))) (cons (suc zero) nil))))))))))
g1-a = refl
lem2 (lf v) a = refl
lem2 (node l r) a with even? a
lem2 : (t : T) (a : ℕ) → g1 t a ≡ g1 t a
lem3 (lf v) a = refl
lem3 (node l r) a with g1 l (suc a)
lem3 : (t : T) (a : ℕ) → app (g1 t a) nil ≡ app (g1 t a) nil
module InALemma where
open import Pre
