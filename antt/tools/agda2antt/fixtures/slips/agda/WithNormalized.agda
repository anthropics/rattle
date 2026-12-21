-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A 'with' in a clause that matches a constructor of an INDEXED family, in a section whose
-- parameter is typed through a one-clause name. Agda then puts the section's parameters AFTER
-- the matched value in the type of the function it makes for the 'with' (measured; why, not
-- read), and the types of the arguments after the matched value it writes NORMALIZED: 's :
-- Same k' stands there as 's : k ≡ k'. The converter puts a function spelled with-N back under
-- its clause by the names of its leading arguments and by its calls, not by how those
-- arguments' types are written (src/lifted.rs, type_prefix).
module WithNormalized where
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

data Ev : ℕ → Set where
  ez  : Ev zero
