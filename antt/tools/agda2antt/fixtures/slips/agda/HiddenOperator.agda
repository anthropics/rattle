-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A hidden argument named like an operator: the converter spells the binder '_≟_' as '-≟-',
-- and written directly after an opening brace that read '{-≟- : …}', which antt takes for
-- the start of a block comment ('unterminated block comment').
-- The brace is followed by a space: in the signature, in the clause's named pattern and
-- at the call sites. The type Dec mentions the operator, so that it stays a hidden argument
-- (one that no later type determines is made explicit). 'sub' and 'subᴺ' take operators whose
-- own first character is a hyphen: spelled with a hyphen for each underscore they would begin
-- '--', which is a line comment wherever it stands; such a spelling has always been written
-- otherwise ('x', 'xᴺ-'), and the two are here so that it stays so.
module HiddenOperator where

open import Base

data Dec (_≟_ : ℕ → ℕ → Bool) : Set where
  mk : Dec _≟_

pick : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → ℕ → ℕ → Bool
pick {_≟_} mk m n = m ≟ n

same : ℕ → ℕ → Bool
same zero zero = true
same zero (suc n) = false
same (suc m) zero = false
same (suc m) (suc n) = same m n

use : Bool
use = pick {_≟_ = same} mk (suc zero) (suc zero)

use-it : use ≡ true
use-it = refl

-- its own hidden operator passed on under the same label
pass : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → ℕ → Bool
pass {_≟_} d n = pick {_≟_ = _≟_} d n n

sub : (_-_ : ℕ → ℕ → ℕ) → ℕ → ℕ
sub _-_ n = n - n

subᴺ : (_-ᴺ_ : ℕ → ℕ → ℕ) → ℕ → ℕ
subᴺ _-ᴺ_ n = n -ᴺ n

-- a constructor's hidden field, matched by name in a clause
data Pack : Set where
  pack : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → Pack
