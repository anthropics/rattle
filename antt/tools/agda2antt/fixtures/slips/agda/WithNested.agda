































  lf   : ℕ → T
  node : T → T → T
  none : Maybe′
  some : ℕ → Maybe′
-- (a) two levels; both matched values are Booleans, so no with-clause binds a variable: the inner
-- (b) the outer with-clause BINDS a variable, k, which the inner matched value and the inner
-- (c) three levels
-- (d) only the INNER function calls 'inner' back: the outer one reaches it through the inner
-- (e) the inner matched value is itself the recursive call
-- (f) three levels, and only the INNERMOST function calls 'only3' back: of these functions the
-- 0 and 0 are even: inner (lf 1) 1 0 = 1 + (1 + 0) = 2
-- 0 and 0 are even: nest (lf 1) 1 0 = 1 + (2 + 0) = 3
-- 0 even, 1 odd: b = 1
-- 0 even, 1 odd: dbl (deep3 (lf 2) 0 2 0) = dbl (2 + (0 + (8 + 0))) = 20
-- 0 is even, 1 is odd: dbl (inner (lf 2) 0 2) = dbl (2 + (0 + 4)) = 12
-- 0 is even, 1 is odd: dbl (nest (lf 2) 0 2) = dbl 4 = 8
-- 0 is even: again (lf 1) 1 = 2 = suc 1, so 1 + again (lf 2) 1 = 1 + 3 = 4
-- 0, 0 even, 1 odd: 1 + deep3 (lf 2) 0 0 1 = 1 + (2 + 8) = 11
-- 0, 0 even, 1 odd: dbl (only3 (lf 2) 0 0 2) = dbl (2 + (0 + (0 + 8))) = 20
-- 0, 0, 0 even: deep3 (lf 1) 0 0 1 = 1 + (0 + (0 + 8)) = 9
-- 0, 0, 0 even: only3 (lf 1) 1 0 0 = 1 + (1 + 0) = 2
-- 1 is odd: 1 + 5 = 6
-- 1 is odd: 1 + again (lf 2) 2 = 5
-- 1 is odd: 1 + nest (lf 2) 2 0 = 1 + (2 + 4) = 7
-- 1 odd: 1 + deep3 (lf 1) 2 0 0 = 1 + (1 + 4) = 6
-- A 'with' nested in a with-clause, whose inner branches call the function back. Agda makes
-- and is called by the outer function only (src/withs.rs; fixtures/slips/README.md)
-- branches use: the inner function is lifted over the clause's variables and k
-- Copyright 2026 Anthropic PBC
-- function's arguments are the clause's variables and its own matched value only
-- middle one calls the innermost only, and reaches its own caller through it and 'only3'
-- one function for each 'with'; the inner one is lifted over the OUTER with-clause's variables
-- pred? 0 = none: step (lf 1) 1 = 2
-- pred? 2 = some 1, 1 is odd: dbl (step (lf 2) 2) = dbl 4 = 8
-- pred? 3 = some 2, 2 is even: 2 + step (lf 1) 2 = 2 + 3 = 5
-- SPDX-License-Identifier: Apache-2.0
again (lf v)     a = plus v a
again (node l r) a with even? a
again (node l r) a | false = suc (again r (suc a))
again (node l r) a | true with again l (suc a)
again (node l r) a | true | suc k = plus k (again r k)
again (node l r) a | true | zero  = a
again : T → ℕ → ℕ
again-it : again (node (lf one) (lf two)) zero ≡ four
again-it = refl
again-odd : again (node (lf zero) (lf two)) one ≡ five
again-odd = refl
data Maybe′ : Set where
data T : Set where
dbl : ℕ → ℕ
dbl n = plus n n
deep3 (lf v)     a b c = plus v (plus (dbl a) (plus (dbl (dbl b)) (dbl (dbl (dbl c)))))
deep3 (node l r) a b c with even? a
deep3 (node l r) a b c | false = suc (deep3 l (suc a) b c)
deep3 (node l r) a b c | true with even? b
deep3 (node l r) a b c | true | false = dbl (deep3 r a (suc b) c)
deep3 (node l r) a b c | true | true with even? c
deep3 (node l r) a b c | true | true | false = plus c (deep3 r a b c)
deep3 (node l r) a b c | true | true | true  = deep3 l a b (suc c)
deep3 : T → ℕ → ℕ → ℕ → ℕ
deep3-a : deep3 (node (lf one) (lf two)) one zero zero ≡ six
deep3-a = refl
deep3-b : deep3 (node (lf one) (lf two)) zero one zero ≡ dbl (dbl five)
deep3-b = refl
deep3-it : deep3 (node (lf one) (lf two)) zero zero zero ≡ suc eight
deep3-it = refl
deep3-it′ : deep3 (node (lf one) (lf two)) zero zero one ≡ suc (dbl five)
deep3-it′ = refl
eight = suc seven
even? (suc (suc n)) = even? n
even? (suc zero)    = false
even? : ℕ → Bool
even? zero          = true
five  = suc four
four  = suc three
inner (lf v)     a b = plus v (plus a (dbl b))
inner (node l r) a b with even? a
inner (node l r) a b | false = plus a b
inner (node l r) a b | true with even? b
inner (node l r) a b | true | false = dbl (inner r a (suc b))
inner (node l r) a b | true | true  = inner l (suc a) b
inner : T → ℕ → ℕ → ℕ
inner-it : inner (node (lf one) (lf two)) zero zero ≡ two
inner-it = refl
inner-it′ : inner (node (lf one) (lf two)) zero one ≡ dbl six
inner-it′ = refl
inner-odd : inner (node (lf one) (lf two)) one five ≡ six
inner-odd = refl
module WithNested where
nest (lf v)     a b = plus v (plus (dbl a) b)
nest (node l r) a b with even? a
nest (node l r) a b | false = suc (nest r (suc a) b)
nest (node l r) a b | true with even? b
nest (node l r) a b | true | false = dbl (nest r a (suc b))
nest (node l r) a b | true | true  = nest l (suc a) b
nest : T → ℕ → ℕ → ℕ
nest-it : nest (node (lf one) (lf two)) zero zero ≡ three
nest-it = refl
nest-it′ : nest (node (lf one) (lf two)) zero one ≡ eight
nest-it′ = refl
nest-odd : nest (node (lf one) (lf two)) one zero ≡ seven
nest-odd = refl
one   = suc zero
one two three four five six seven eight : ℕ
only3 (lf v)     a b c = plus v (plus a (plus (dbl b) (dbl (dbl c))))
only3 (node l r) a b c with even? a
only3 (node l r) a b c | false = a
only3 (node l r) a b c | true with even? b
only3 (node l r) a b c | true | false = b
only3 (node l r) a b c | true | true with even? c
only3 (node l r) a b c | true | true | false = dbl (only3 r a b (suc c))
only3 (node l r) a b c | true | true | true  = only3 l (suc a) b c
only3 : T → ℕ → ℕ → ℕ → ℕ
only3-b : only3 (node (lf one) (lf two)) zero one zero ≡ one
only3-b = refl
only3-it : only3 (node (lf one) (lf two)) zero zero zero ≡ two
only3-it = refl
only3-it′ : only3 (node (lf one) (lf two)) zero zero one ≡ dbl (dbl five)
only3-it′ = refl
open import Base
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
pred? (suc n) = some n
pred? : ℕ → Maybe′
pred? zero    = none
seven = suc six
six   = suc five
step (lf v)     a = plus v a
step (node l r) a with pred? a
step (node l r) a | none = step l (suc a)
step (node l r) a | some k with even? k
step (node l r) a | some k | false = dbl (step r (suc k))
step (node l r) a | some k | true  = plus k (step l k)
step : T → ℕ → ℕ
step-it : step (node (lf one) (lf two)) zero ≡ two
step-it = refl
step-it′ : step (node (lf one) (lf two)) three ≡ five
step-it′ = refl
step-odd : step (node (lf one) (lf two)) two ≡ eight
step-odd = refl
three = suc two
two   = suc one
