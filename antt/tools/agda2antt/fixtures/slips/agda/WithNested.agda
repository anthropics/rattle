-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' nested in a with-clause, whose inner branches call the function back. Agda makes
-- one function for each 'with'; the inner one is lifted over the OUTER with-clause's variables
-- and is called by the outer function only (src/withs.rs; fixtures/slips/README.md)
module WithNested where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

even? : ℕ → Bool
even? zero          = true
even? (suc zero)    = false
even? (suc (suc n)) = even? n

data T : Set where
  lf   : ℕ → T
  node : T → T → T

-- (a) two levels; both matched values are Booleans, so no with-clause binds a variable: the inner
-- function's arguments are the clause's variables and its own matched value only
nest : T → ℕ → ℕ → ℕ
nest (lf v)     a b = plus v (plus (dbl a) b)
nest (node l r) a b with even? a
nest (node l r) a b | true with even? b
nest (node l r) a b | true | true  = nest l (suc a) b
nest (node l r) a b | true | false = dbl (nest r a (suc b))
nest (node l r) a b | false = suc (nest r (suc a) b)

data Maybe′ : Set where
  none : Maybe′
  some : ℕ → Maybe′

pred? : ℕ → Maybe′
pred? zero    = none
pred? (suc n) = some n

-- (b) the outer with-clause BINDS a variable, k, which the inner matched value and the inner
-- branches use: the inner function is lifted over the clause's variables and k
step : T → ℕ → ℕ
step (lf v)     a = plus v a
step (node l r) a with pred? a
step (node l r) a | none = step l (suc a)
step (node l r) a | some k with even? k
step (node l r) a | some k | true  = plus k (step l k)
step (node l r) a | some k | false = dbl (step r (suc k))

-- (c) three levels
deep3 : T → ℕ → ℕ → ℕ → ℕ
deep3 (lf v)     a b c = plus v (plus (dbl a) (plus (dbl (dbl b)) (dbl (dbl (dbl c)))))
deep3 (node l r) a b c with even? a
deep3 (node l r) a b c | false = suc (deep3 l (suc a) b c)
deep3 (node l r) a b c | true with even? b
deep3 (node l r) a b c | true | false = dbl (deep3 r a (suc b) c)
deep3 (node l r) a b c | true | true with even? c
deep3 (node l r) a b c | true | true | true  = deep3 l a b (suc c)
deep3 (node l r) a b c | true | true | false = plus c (deep3 r a b c)

-- (d) only the INNER function calls 'inner' back: the outer one reaches it through the inner
inner : T → ℕ → ℕ → ℕ
inner (lf v)     a b = plus v (plus a (dbl b))
inner (node l r) a b with even? a
inner (node l r) a b | false = plus a b
inner (node l r) a b | true with even? b
inner (node l r) a b | true | true  = inner l (suc a) b
inner (node l r) a b | true | false = dbl (inner r a (suc b))

-- (e) the inner matched value is itself the recursive call
again : T → ℕ → ℕ
again (lf v)     a = plus v a
again (node l r) a with even? a
again (node l r) a | false = suc (again r (suc a))
again (node l r) a | true with again l (suc a)
again (node l r) a | true | zero  = a
again (node l r) a | true | suc k = plus k (again r k)

-- (f) three levels, and only the INNERMOST function calls 'only3' back: of these functions the
-- middle one calls the innermost only, and reaches its own caller through it and 'only3'
only3 : T → ℕ → ℕ → ℕ → ℕ
only3 (lf v)     a b c = plus v (plus a (plus (dbl b) (dbl (dbl c))))
only3 (node l r) a b c with even? a
only3 (node l r) a b c | false = a
