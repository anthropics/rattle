















  go : ℕ → T
  go : ℕ → ℕ
  go m = pick (g n) g′
  go m = plus f′ (f n)
  g′ : T
  leaf : Tree
  node : (ℕ → Tree) → Tree
  o′ : T
  where
  where
-- 'let e = … in' around arguments it has already rendered; the first argument is the IMPORTED
-- a record pattern prints one binder 'r'; the right-hand sides mean the IMPORTED r
-- a where-helper that calls its parent back (the clause names the hypothesis f′) and uses
-- against an own constructor: the import is printed qualified, or the written name is primed
-- Copyright 2026 Anthropic PBC
-- e, so the let is primed past it ('let e′ = plus e e in (elim e […])')
-- Every equation below states Agda's value; the captured text gave another.
-- for an applied pattern λ (here through an INLINE'd case function) the converter writes
-- f′, an elim case's hypothesis hᴰ, the e of a let) against IMPORTED names spelled like them, and
-- Names the converter writes as TEXT (a record pattern's binder r, a where-helper's hypothesis
-- past it (the hypothesis past the constructor, the let past an argument rendered before it).
-- recursion through a function-space field becomes one 'elim' with the hypothesis hᴰ; the body
-- SPDX-License-Identifier: Apache-2.0
-- the hypothesis of g's where-helper would be g′: an own CONSTRUCTOR is spelled so
-- the IMPORTED f′
-- uses the IMPORTED hᴰ
case2 : ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ
case2 a b h = h a b
data T : Set where
data Tree : Set where
f (suc n) = go zero
f : ℕ → ℕ
f zero = zero
f-it : f (suc zero) ≡ suc (suc (suc zero))
f-it = refl
g (suc n) = go zero
g : ℕ → T
g zero = o′
g-it : g (suc zero) ≡ g′
g-it = refl
k (mk a b) = r
k : R → R
k-it : R.a (k (mk (suc zero) zero)) ≡ zero
k-it = refl
l : ℕ
l = case2 e (plus e e) (λ { zero b → b ; (suc a) b → a })
l-it : l ≡ zero
l-it = refl
module TextNames where
open import Base
open import TextNamesDep
pick : T → T → T
pick a b = b
size (node h) = plus (hᴰ zero) (size (h zero))
size : Tree → ℕ
size leaf = zero
size-it : size (node (λ _ → leaf)) ≡ suc (suc (suc zero))
size-it = refl
{-# INLINE case2 #-}
