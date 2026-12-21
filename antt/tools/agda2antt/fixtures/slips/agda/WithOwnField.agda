-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A with-branch whose 'refl' determines a variable that the TYPE of the clause's recursive field
-- mentions: the function Agda makes for the 'with' has the field as an argument of its own, and its
-- call of the function on that copy is made in the clause and handed to it (src/lift.rs)
module WithOwnField where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

data Ty : Set where
  atom : ℕ → Ty
  wrap : Ty → Ty

data Atom? (e : Ty) : Set where
  yes : (n : ℕ) → e ≡ atom n → Atom? e
  no  : Atom? e

atom? : (e : Ty) → Atom? e
atom? (atom n) = yes n refl
atom? (wrap e) = no

-- derivations between two expressions; 'via' goes through a third, e, which is hidden
data D : Ty → Ty → Set where
  base : (n : ℕ) → D (atom n) (atom n)
  step : {a b : Ty} → D a b → D (wrap a) (wrap b)
  via  : {e a b : Ty} → D e a → D e b → D a b
  thru : {e a b : Ty} → D a b → D e a → D a b

-- (a) 'refl : e ≡ atom n' determines e, and H1 : D e a and H2 : D e b have e in their types: the
-- with-function has e, H1 and H2 as its own, and 'size H1 (suc k)', 'size H2 k' are on its copies
size : {a b : Ty} → D a b → ℕ → ℕ
size (base n)            k = plus n k
size (step H)            k = suc (size H k)
size (thru H0 H1)        k = size H0 k
size (via {e = e} H1 H2) k with atom? e
... | yes n refl = plus n (size H1 (suc k))
... | no         = dbl (size H2 k)

-- a number tagged with an expression: a family over Ty, so that an argument's TYPE can mention e
data Is : Ty → Set where
  here : (e : Ty) → ℕ → Is e

count : {e : Ty} → Is e → ℕ
count (here e m) = m

-- (b) the TYPE of the argument after the field mentions the determined variable: 'both H1' wants
-- an 'Is e', which is 'Is (atom n)' once the match has determined e; two calls in one branch go to
-- the same field with different arguments
both : {a b : Ty} → D a b → Is a → ℕ
both (base n)            i = plus n (count i)
both (step H)            i = suc (both H (here _ (count i)))
both (thru H0 H1)        i = both H0 i
both (via {e = e} H1 H2) i with atom? e
