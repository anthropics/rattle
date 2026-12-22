














  cons : ℕ → L → L
  lf : ℕ → T
  nil : L
  node : T → T → T
  none : Maybe′
  one : ℕ → Tri
  some : ℕ → Maybe′
  tag : (n : ℕ) → L → Tag n
  three : ℕ → ℕ → ℕ → Tri
  two : ℕ → ℕ → Tri
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
app (cons x xs) ys = cons x (app xs ys)
app : L → L → L
app nil ys = ys
data L : Set where
data Maybe′ : Set where
data T : Set where
data Tag : ℕ → Set where
data Tri : Set where
even? (suc (suc n)) = even? n
even? (suc zero) = false
even? : ℕ → Bool
even? zero = true
mapL : (ℕ → L) → L → L
mapL f (cons x xs) = app (f x) (mapL f xs)
mapL f nil = nil
mkTri (suc (suc a)) b = three a (suc b) (suc (suc (suc (plus a b))))
mkTri (suc zero) b = two b (suc (suc b))
mkTri : ℕ → ℕ → Tri
mkTri zero b = one (suc b)
module Pre where
n1 = suc zero
n1 n2 n3 n4 n5 : ℕ
n2 = suc n1
n3 = suc n2
n4 = suc n3
n5 = suc n4
open import Base public
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero n = n
pred? (suc n) = some n
pred? : ℕ → Maybe′
pred? zero = none
tA = node (lf n1) (lf n2)
tA tB tC : T
tB = node (node (lf n1) (lf n2)) (lf n3)
tC = node (node (lf n1) (node (lf n4) (lf n5))) (node (lf n2) (lf n3))
untag (tag _ xs) = xs
untag : {n : ℕ} → Tag n → L
