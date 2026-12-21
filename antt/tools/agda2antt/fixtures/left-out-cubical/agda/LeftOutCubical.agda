-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- fixtures/left-out, continued: the places where the converter prints a binder or a constructor by a
-- road of its own, which cubical Agda alone reaches.
module LeftOutCubical where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

-- A marked binder whose type is the interval, which is printed '𝕀' and not as other types are.
dot : Nat → .(i : I) → Nat
dot n i = n

erased : Nat → (@0 i : I) → Nat
erased n i = n

hidden : Nat → .{i : I} → Nat
hidden n = n

inside : ((@0 i : I) → Nat) → Nat
inside f = f i0

-- whole
plain : Nat → (i : I) → Nat
plain n i = n

-- An ARGUMENT that is a proof of IsOne is never written, whatever it looks like: the head's type
-- says that it is one. All are whole but 'own', whose type antt has no text for.
atAVariable : (φ : I) (u : Partial φ Nat) → .(o : IsOne φ) → Nat
atAVariable φ u o = u o

atAgda'sProof : (u : Partial i1 Nat) → Nat
atAgda'sProof u = u itIsOne

own : IsOne i1
own = itIsOne

atAProofOfOne'sOwn : (u : Partial i1 Nat) → Nat
atAProofOfOne'sOwn u = u own

