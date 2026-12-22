

















  both : ℕ
  both = plus sf (plus (size a) (size a))
  cl : ℕ
  cl = count l
  cr : ℕ
  cr = count r
  da : {m n : ℕ} → D m → D n → D (plus m n)
  dl : D zero
  go : ℕ
  go = walk r (plus (walk l (suc a)) (walk l (suc a)))
  leaf : Tree
  node : Tree → Tree → Tree
  rr : ℕ
  rr = right r
  sf : ℕ
  sf = size f
  where
  where
  where
  where
-- a 'with' whose branches call the parent on different fields
-- a field that no helper calls the parent on gets no hypothesis: only the right one is named
-- an indexed family one of whose constructors ends at a stuck application ('plus m n'): antt
-- and names a hypothesis after each field called on: 'count (node (l → count′) (r → count′′))'.
-- Copyright 2026 Anthropic PBC
-- equality for each
-- hypotheses exchanged give another value)
-- makes the match by index equations, and each hypothesis takes the index, the field and one
-- one helper on both fields, one call inside the other's argument
-- recursive fields of the clause's pattern. The converter prints them under the clause's 'where'
-- SPDX-License-Identifier: Apache-2.0
-- two helpers, each on its own field (the right subtree counts twice, so that the two
-- Where-helpers and a with-function of ONE clause that call their parent back on TWO different
... | false = suc (spine l)
... | true  = suc (spine r)
count (node l r) = plus cl (plus cr cr)
count : Tree → ℕ
count leaf       = suc zero
count-it : count t ≡ suc (suc (suc (suc (suc zero))))
count-it = refl
d : D zero
d = da dl (da dl dl)
data D : ℕ → Set where
data Tree : Set where
isLeaf (node _ _) = false
isLeaf : Tree → Bool
isLeaf leaf       = true
module TwoFields where
open import Base
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
right (node l r) = suc rr
right : Tree → ℕ
right leaf       = zero
right-it : right t ≡ suc zero
right-it = refl
size (da f a) = suc both
size : {m : ℕ} → D m → ℕ
size dl       = zero
size-it : size d ≡ suc (suc (suc zero))
size-it = refl
spine (node l r) with isLeaf l
spine : Tree → ℕ
spine leaf       = zero
spine-it : spine t ≡ suc (suc zero)
spine-it = refl
t : Tree
t = node (node leaf leaf) leaf
walk (node l r) a = go
walk : Tree → ℕ → ℕ
walk leaf       a = a
walk-it : walk t zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
walk-it = refl
