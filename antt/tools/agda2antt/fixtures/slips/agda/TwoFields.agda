-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Where-helpers and a with-function of ONE clause that call their parent back on TWO different
-- recursive fields of the clause's pattern. The converter prints them under the clause's 'where'
-- and names a hypothesis after each field called on: 'count (node (l → count′) (r → count′′))'.
module TwoFields where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree

-- two helpers, each on its own field (the right subtree counts twice, so that the two
-- hypotheses exchanged give another value)
count : Tree → ℕ
count leaf       = suc zero
count (node l r) = plus cl (plus cr cr)
  where
  cl : ℕ
  cl = count l
  cr : ℕ
  cr = count r

-- one helper on both fields, one call inside the other's argument
walk : Tree → ℕ → ℕ
walk leaf       a = a
walk (node l r) a = go
  where
  go : ℕ
  go = walk r (plus (walk l (suc a)) (walk l (suc a)))

t : Tree
t = node (node leaf leaf) leaf

count-it : count t ≡ suc (suc (suc (suc (suc zero))))
count-it = refl

walk-it : walk t zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
walk-it = refl

