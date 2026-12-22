





















      val : ℕ
    field
    n : ℕ
    test : ℕ → Bool
    test m = val ≟ m
  call : (n : ℕ) → Box n → ℕ → Bool
  call n b m = Box.test b m
  field
  mk : Dec _≟_
  pack : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → Pack
  record Box (n : ℕ) : Set where
  tag : (n : ℕ) → Tag n
-- '--', which is a line comment wherever it stands; such a spelling has always been written
-- 'record R {-≟- : …} (v : Dec -≟-) {d : Foo -≟-} (w : Tag d)' was read 'record R (w : Tag d)',
-- (one that no later type determines is made explicit). 'sub' and 'subᴺ' take operators whose
-- a constructor's hidden field, matched by name in a clause
-- A hidden argument named like an operator: the converter spells the binder '_≟_' as '-≟-',
-- A parameter telescope: binders stand side by side with no arrow between them, so the text
-- and written directly after an opening brace that read '{-≟- : …}', which antt takes for
-- at the call sites. The type Dec mentions the operator, so that it stays a hidden argument
-- Copyright 2026 Anthropic PBC
-- EXPLICIT module parameter named like an operator. A function defined inside a record's
-- file with calls only held the balanced form alone, which antt read as comments.
-- from a '{-' to a later '-}' was ONE block comment and what was left still parsed:
-- has '{ -≟- : …}' and every call of it passes the parameter on by name, '{ -≟- = -≟-}': a
-- has four, without a word. 'r' fits the record of four only.
-- its d the top-level d below, and antt admitted a record of one parameter where this one
-- its own hidden operator passed on under the same label
-- module takes the module's and the record's parameters as HIDDEN arguments, so its signature
-- otherwise ('x', 'xᴺ-'), and the two are here so that it stays so.
-- own first character is a hyphen: spelled with a hyphen for each underscore they would begin
-- SPDX-License-Identifier: Apache-2.0
-- The brace is followed by a space: in the signature, in the clause's named pattern and
-- the start of a block comment ('unterminated block comment').
-- Where the form arises in real code: an
box : WithOp.Box same zero
box = record { val = suc zero }
call-it : WithOp.call same zero box (suc zero) ≡ true
call-it = refl
d : ℕ
d = suc (suc zero)
data Dec (_≟_ : ℕ → ℕ → Bool) : Set where
data Pack : Set where
data Tag : ℕ → Set where
Foo : (ℕ → ℕ → Bool) → Set
Foo _ = ℕ
module HiddenOperator where
module WithOp (_≟_ : ℕ → ℕ → Bool) where
open import Base
pass : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → ℕ → Bool
pass {_≟_} d n = pick {_≟_ = _≟_} d n n
pick : {_≟_ : ℕ → ℕ → Bool} → Dec _≟_ → ℕ → ℕ → Bool
pick {_≟_} mk m n = m ≟ n
r : R {_≟_ = same} mk {d = zero} (tag zero)
r = record { n = zero }
record R {_≟_ : ℕ → ℕ → Bool} (v : Dec _≟_) {d : Foo _≟_} (w : Tag d) : Set where
same (suc m) (suc n) = same m n
same (suc m) zero = false
same : ℕ → ℕ → Bool
same zero (suc n) = false
same zero zero = true
sub : (_-_ : ℕ → ℕ → ℕ) → ℕ → ℕ
sub _-_ n = n - n
subᴺ : (_-ᴺ_ : ℕ → ℕ → ℕ) → ℕ → ℕ
subᴺ _-ᴺ_ n = n -ᴺ n
unpack (pack {_≟_ = f} d) n = f n n
unpack : Pack → ℕ → Bool
use : Bool
use = pick {_≟_ = same} mk (suc zero) (suc zero)
use-it : use ≡ true
use-it = refl
