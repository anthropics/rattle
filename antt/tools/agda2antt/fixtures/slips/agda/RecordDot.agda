











    base : {g : M.Con} → Rel one g
    Con : Set
    fst : A
    snd : B fst
    step : {g : M.Con} → Rel one g → Rel two (g , M.z)
    Tm  : Con → Set
    z   : {g : Con} → Tm g
  -- Rel's second index is a VARIABLE o in the types of ctx and con
  -- the type of the second index is computed from the first
  con : {o : Pair M.Con M.Tm} → Rel two o → M.Con
  con {o} (step d) = Pair.fst o
  constructor _,_
  ctx (step d) = d
  ctx : {o : Pair M.Con M.Tm} → Rel two o → Rel one (Pair.fst o)
  data Rel : (r : Tag) → Out r → Set where
  field
  field
  one two : Tag
  Out : Tag → Set
  Out one = M.Con
  Out two = Pair M.Con M.Tm
  private module M = Sig M
-- A variable of a record type that a LATER match in the same clause refines. Agda stores it as
-- antt has no such patterns: the converter writes the one variable o and reads g as o's field.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the record's constructor pattern, a bound variable and a dot: 'ctx {o = (g , .z)} (step {.g} d)'.
con-is : con nat (step (base {g = suc zero})) ≡ suc zero
con-is = refl
data Tag : Set where
module _ (M : Sig) where
module RecordDot where
nat : Sig
nat = record { Con = ℕ ; Tm = λ _ → ℕ ; z = zero }
open import Base
record Pair (A : Set) (B : A → Set) : Set where
record Sig : Set₁ where
