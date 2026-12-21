
















    fst snd : ℕ
  constructor pair
  field
  P : ℕ
  P = worth pound
  penny pound : Coin
  rich : ℕ
  rich = plus sum Purse.P
  sum : ℕ
  sum = plus fst (plus snd snd)
  swap : Pair
  swap = record { fst = snd ; snd = fst }
  under : let Q = P in {P : ℕ} → P ≡ Q → ℕ
  under {P} _ = suc P
  worth : Coin → ℕ
  worth penny = unit
  worth pound = plus unit two
-- Copyright 2026 Anthropic PBC
-- Named modules that the file needs, and that need the file.
-- SPDX-License-Identifier: Apache-2.0
data Coin : Set where
flip : Coin → Coin
flip penny = pound
flip pound = penny
label : let u = unit in {Purse unit : ℕ} → Purse ≡ Purse.P → unit ≡ u → ℕ
label {Purse} {unit} _ _ = plus Purse unit
label-is : label refl refl ≡ plus (Purse.worth (flip pound)) Purse
label-is = refl
module Below where
module Purse where
open import Base
Purse : ℕ
Purse = three
record Pair : Set where
rich-is : Pair.rich (Pair.swap (pair one zero)) ≡ plus two three
rich-is = refl
under-is : Purse.under refl ≡ suc three
under-is = refl
unit : ℕ
unit = one
