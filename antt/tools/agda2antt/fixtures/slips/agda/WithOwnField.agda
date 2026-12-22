






















  atom : ℕ → Ty
  base : (n : ℕ) → D (atom n) (atom n)
  here : (e : Ty) → ℕ → Is e
  no  : Atom? e
  step : {a b : Ty} → D a b → D (wrap a) (wrap b)
  thru : {e a b : Ty} → D a b → D e a → D a b
  via  : {e a b : Ty} → D e a → D e b → D a b
  wrap : Ty → Ty
  yes : (n : ℕ) → e ≡ atom n → Atom? e
-- (a) 'refl : e ≡ atom n' determines e, and H1 : D e a and H2 : D e b have e in their types: the
-- (b) the TYPE of the argument after the field mentions the determined variable: 'both H1' wants
-- (c) one field the with-function takes from the clause (H0, whose type does not mention e) and
-- a number tagged with an expression: a family over Ty, so that an argument's TYPE can mention e
-- A with-branch whose 'refl' determines a variable that the TYPE of the clause's recursive field
-- an 'Is e', which is 'Is (atom n)' once the match has determined e; two calls in one branch go to
-- call of the function on that copy is made in the clause and handed to it (src/lift.rs)
-- Copyright 2026 Anthropic PBC
-- derivations between two expressions; 'via' goes through a third, e, which is hidden
-- e is 'atom 3': 3 + size (base 3) 2 = 3 + (3 + 2) = 8
-- e is 'atom 3': both (base 3) (here _ 3) + both (base 3) (here _ 2) = (3 + 3) + (3 + 2) = 11
-- e is 'atom 3': mixed (base 3) 1 + mixed (base 3) 2 = (3 + 1) + (3 + 2) = 9
-- e is 'wrap (atom 1)': both (step (base 1)) (here _ 4) = 1 + (1 + 4) = 6
-- e is 'wrap (atom 1)': dbl (mixed (step (base 1)) 2) = dbl (1 + (1 + 2)) = 8
-- e is 'wrap (atom 1)': dbl (size (step (base 1)) 1) = dbl (1 + (1 + 1)) = 6
-- mentions: the function Agda makes for the 'with' has the field as an argument of its own, and its
-- one it has as its own (H1): its call on H0 goes through the clause's hypothesis, its call on H1
-- SPDX-License-Identifier: Apache-2.0
-- the same field with different arguments
-- through the new argument, and it stays a helper under the clause's 'where'
-- with-function has e, H1 and H2 as its own, and 'size H1 (suc k)', 'size H2 k' are on its copies
... | no         = both H2 (here e (count i))
... | no         = dbl (mixed H0 (suc k))
... | no         = dbl (size H2 k)
... | yes n refl = plus (both H1 (here (atom n) n)) (both H1 (here (atom n) (count i)))
... | yes n refl = plus (mixed H0 k) (mixed H1 (suc k))
... | yes n refl = plus n (size H1 (suc k))
atom? (atom n) = yes n refl
atom? (wrap e) = no
atom? : (e : Ty) → Atom? e
both (base n)            i = plus n (count i)
both (step H)            i = suc (both H (here _ (count i)))
both (thru H0 H1)        i = both H0 i
both (via {e = e} H1 H2) i with atom? e
both : {a b : Ty} → D a b → Is a → ℕ
both-it : both d3 (here (atom three) two) ≡ plus six five
both-it = refl
both-it′ : both dw (here (wrap (atom one)) four) ≡ six
both-it′ = refl
count (here e m) = m
count : {e : Ty} → Is e → ℕ
d3 : D (atom three) (atom three)
d3 = via (base three) (base three)
data Atom? (e : Ty) : Set where
data D : Ty → Ty → Set where
data Is : Ty → Set where
data Ty : Set where
dbl : ℕ → ℕ
dbl n = plus n n
dt : D (atom three) (atom three)
dt = thru (base three) (base three)
dtw : D (wrap (atom one)) (wrap (atom one))
dtw = thru (step (base one)) (step (base one))
dw : D (wrap (atom one)) (wrap (atom one))
dw = via (step (base one)) (step (base one))
eight = suc seven
five  = suc four
four  = suc three
mixed (base n)             k = plus n k
mixed (step H)             k = suc (mixed H k)
mixed (thru {e = e} H0 H1) k with atom? e
mixed (via H1 H2)          k = k
mixed : {a b : Ty} → D a b → ℕ → ℕ
mixed-it : mixed dt one ≡ suc eight
mixed-it = refl
mixed-it′ : mixed dtw one ≡ eight
mixed-it′ = refl
module WithOwnField where
one   = suc zero
one two three four five six seven eight : ℕ
open import Base
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
seven = suc six
six   = suc five
size (base n)            k = plus n k
size (step H)            k = suc (size H k)
size (thru H0 H1)        k = size H0 k
size (via {e = e} H1 H2) k with atom? e
size : {a b : Ty} → D a b → ℕ → ℕ
size-it : size d3 one ≡ eight
size-it = refl
size-it′ : size dw one ≡ six
size-it′ = refl
three = suc two
two   = suc one
