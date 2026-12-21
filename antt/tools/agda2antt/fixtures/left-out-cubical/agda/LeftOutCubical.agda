


















  @0 squash : (x y : ErasedSquash) (p q : x ≡ y) → p ≡ q
  inc : A → Squashed A
  inc : Nat → ErasedSquash
  inc : SquashedVaried n
  squash : (x y : Squashed A) (p q : x ≡ y) → p ≡ q
  squash : (x y : SquashedVaried n) (p q : x ≡ y) → p ≡ q
  up : SquashedVaried (suc n) → SquashedVaried n
-- A marked binder whose type is the interval, which is printed '𝕀' and not as other types are.
-- A set truncation's constructor is written as a hub and a spoke (src/emit/trunc.rs). Not if it is
-- An ARGUMENT that is a proof of IsOne is never written, whatever it looks like: the head's type
-- Any other irrelevant argument is printed, also one that Agda.Primitive.Cubical declares. (The mark
-- constructor's type, which the definition that stands for 'squash' is printed from.
-- Copyright 2026 Anthropic PBC
-- erased: it is left as written, with the hole.
-- fixtures/left-out, continued: the places where the converter prints a binder or a constructor by a
-- is the hole in the signature.)
-- no hole: the same with a parameter that varies, which is printed as an index. (antt refuses the
-- or a proof variable. The type of 'u' is a name here. ('Named' itself has no text in antt.)
-- road of its own, which cubical Agda alone reaches.
-- says that it is one. All are whole but 'own', whose type antt has no text for.
-- SPDX-License-Identifier: Apache-2.0
-- type for its hub.)
-- Where the head's type does not say it, a proof is known by what it is: one of Agda's three proofs,
-- whole
-- whole: nothing is marked here. Under --erasure Agda itself marks the parameter erased in the
atAgda'sProof : (u : Partial i1 Nat) → Nat
atAgda'sProof u = u itIsOne
atANegation : (.(i : I) → Nat) → I → Nat
atANegation f j = f (primINeg j)
atAnEnd : (.(i : I) → Nat) → Nat
atAnEnd f = f i0
atAPartialP : (u : PartialP i1 (λ _ → Nat)) → Nat
atAPartialP u = u own
atAProofOfOne'sOwn : (u : Partial i1 Nat) → Nat
atAProofOfOne'sOwn u = u own
atAVariable : (φ : I) (u : Partial φ Nat) → .(o : IsOne φ) → Nat
atAVariable φ u o = u o
data ErasedSquash : Set where
data Squashed (A : Set) : Set where
data SquashedVaried (n : Nat) : Set where
dot : Nat → .(i : I) → Nat
dot n i = n
erased : Nat → (@0 i : I) → Nat
erased n i = n
hidden : Nat → .{i : I} → Nat
hidden n = n
inside : ((@0 i : I) → Nat) → Nat
inside f = f i0
known : (u : Named i1) → Nat
known u = u itIsOne
knownVariable : (φ : I) (u : Named φ) → .(o : IsOne φ) → Nat
knownVariable φ u o = u o
module LeftOutCubical where
Named : I → SSet
Named φ = Partial φ Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
own : IsOne i1
own = itIsOne
plain : Nat → (i : I) → Nat
plain n i = n
