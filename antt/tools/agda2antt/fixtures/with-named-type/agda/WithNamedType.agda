













  -- the with-function calls 'pick' back on a field of the clause's pattern
  ... | false = pick r (suc (suc a))
  ... | true  = pick l (suc a)
  differ : Cmp i n
  lf   : ℕ → T
  node : T → T → T
  pick (lf v)     a = plus v (plus k a)
  pick (node l r) a with even? a
  pick : T → ℕ → ℕ
  same   : i ≡ n → Cmp i n
-- (../README.md)
-- 2.8.0 keeps the name in the type of the with-function it makes for this module; where it writes
-- A 'with' in a function of a section whose parameter is typed through a one-clause NAME. Agda
-- A 'with' nested in a with-clause of a function that must keep a variable as its own (the
-- A 'with' whose branch matches 'refl' and so DETERMINES a variable of the parent's clause: in
-- a = 0 is even: pick l 1; l = node (lf 1) (lf 2), 1 is odd: pick (lf 2) 3 = 2 + (3 + 3) = 8
-- A with-clause that matches on the RECURSIVE FIELD l of the parent's clause: the function Agda
-- Copyright 2026 Anthropic PBC
-- makes for the 'with' must keep l as an argument of its own, and no induction hypothesis of
-- need b as an argument of its own. The converter does not do that under a with-clause: holes
-- out whole either way, and the unit test also edits this module's dump to that shape
-- outer match determines n): no helper of such a function is put back, the group stays holes
-- SPDX-License-Identifier: Apache-2.0
-- such a type unfolded (fixtures/slips WithNormalized) the converter does not mind: 'pick' comes
-- the clause stands for its calls of 'deep' on that copy or a part of it: the group stays holes
-- the function Agda makes for it that clause has a dot where the parent's clause has the
-- The INNER with-clauses match on a variable of nestq's own clause (b), so the inner function would
-- the name, a COPY made by the module application: 'Same k' is 'k ≡ k'
-- variable (n) as an argument of its own (fixtures/slips WithDetermines has the shapes)
-- variable. A where-helper cannot match on the clause's variables, so the function keeps that
... | differ    = reach l i n
... | same refl = reach r i i
cmp : (i n : ℕ) → Cmp i n
cmp i n = differ
data Cmp (i n : ℕ) : Set where
data T : Set where
deep (lf v)              a = plus v a
deep (node (lf v)     r) a | true  = plus v (deep r a)
deep (node (node x y) r) a | true  = deep x (suc a)
deep (node l r)          a with even? a
deep (node l r)          a | false = suc (deep l (suc a))
deep : T → ℕ → ℕ
even? (suc (suc n)) = even? n
even? (suc zero)    = false
even? : ℕ → Bool
even? zero          = true
module _ (k : ℕ) (s : Same k) where
module WithNamedType where
nestp (lf v)     i n = plus v (plus i n)
nestp (node l r) i .i | same refl with even? i
nestp (node l r) i .i | same refl | false = nestp l (suc i) i
nestp (node l r) i .i | same refl | true  = nestp r i i
nestp (node l r) i n  | differ = nestp l i n
nestp (node l r) i n with cmp i n
nestp : T → ℕ → ℕ → ℕ
nestq (lf v)     b     a = plus v a
nestq (node l r) b     a with even? a
nestq (node l r) b     a | false = nestq l b (suc a)
nestq (node l r) b     a | true with even? (suc a)
nestq (node l r) false a | true | w = nestq r true a
nestq (node l r) true  a | true | w = nestq l false a
nestq : T → Bool → ℕ → ℕ
one   = suc zero
one two three : ℕ
open import Base
open import Par T using (Same)
pick-it : pick three refl (node (node (lf one) (lf two)) (lf zero)) zero ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
pick-it = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
reach (lf v)     i n = plus v (plus i n)
reach (node l r) i n with cmp i n
reach : T → ℕ → ℕ → ℕ
three = suc two
two   = suc one
