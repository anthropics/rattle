









  -- the two branches differ, and each calls 'pick' back on the field of the clause's pattern
  ... | false = suc (pick e (suc (suc a)))
  ... | true  = pick e (suc a)
  ess : {n : ℕ} → Ev n → Ev (suc (suc n))
  ez  : Ev zero
  pick (ess e) a with even? a
  pick : {n : ℕ} → Ev n → ℕ → ℕ
  pick ez      a = plus k (dbl a)
-- A 'with' in a clause that matches a constructor of an INDEXED family, in a section whose
-- arguments' types are written (src/lifted.rs, type_prefix).
-- Copyright 2026 Anthropic PBC
-- its clause by the names of its leading arguments and by its calls, not by how those
-- k = 1, a = 0 (even): pick (ess ez) 1; 1 is odd: suc (pick ez 3) = suc (1 + 6) = 8
-- k = 1, a = 1 (odd): suc (pick (ess ez) 3); 3 is odd: suc (suc (pick ez 5)) = 2 + (1 + 10) = 13
-- parameter is typed through a one-clause name. Agda then puts the section's parameters AFTER
-- read), and the types of the arguments after the matched value it writes NORMALIZED: 's :
-- Same k' stands there as 's : k ≡ k'. The converter puts a function spelled with-N back under
-- SPDX-License-Identifier: Apache-2.0
-- the matched value in the type of the function it makes for the 'with' (measured; why, not
-- the name: 'Same k' is 'k ≡ k'
data Ev : ℕ → Set where
dbl : ℕ → ℕ
dbl n = plus n n
even? (suc (suc n)) = even? n
even? (suc zero)    = false
even? : ℕ → Bool
even? zero          = true
four  = suc three
module _ (k : ℕ) (s : Same k) where
module WithNormalized where
one   = suc zero
one two three four : ℕ
open import Base
pick-it : pick one refl (ess (ess ez)) zero ≡ dbl four
pick-it = refl
pick-it′ : pick one refl (ess (ess ez)) one ≡ suc (dbl (plus four two))
pick-it′ = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
Same : ℕ → Set
Same n = n ≡ n
three = suc two
two   = suc one
