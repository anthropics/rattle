











  da : {m n : ℕ} → D m → D n → D (plus m n)
  dl : D zero
  go : ℕ → ℕ
  go y = app (λ b → tot f b) (plus (tot x y) (tot x y))
  r : ℕ
  r = app (λ b → cnt f b) (suc a)
  where
  where
-- 'cnt f'. At a match that antt makes by index equations a recursive call may not be a section,
-- 'da' ends at 'plus m n', which cannot compute: antt matches on 'D' by index equations
-- a hidden argument between the matched one and the one the section leaves out
-- A recursive call handed over as a function: 'λ b → cnt f b' is stored by Agda as the section
-- a where-helper hands its parent over
-- Copyright 2026 Anthropic PBC
-- dropped argument give another value
-- so the converter writes the call out again.
-- SPDX-License-Identifier: Apache-2.0
-- the left subtree's count is doubled before the right one takes it: exchanged fields or a
app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
cnt (da f x) a = app (λ b → cnt x b) (plus r r)
cnt : {m : ℕ} → D m → ℕ → ℕ
cnt dl       a = suc a
cnt-it : cnt d zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))
cnt-it = refl
d : D zero
d = da dl (da dl dl)
data D : ℕ → Set where
module Section where
open import Base
pick (da f x) {b}     a = app (λ c → pick f {b} c) (pick x {b} a)
pick : {m : ℕ} → D m → {b : Bool} → ℕ → ℕ
pick dl       {false} a = suc a
pick dl       {true}  a = a
pick-it : pick d {false} zero ≡ suc (suc (suc zero))
pick-it = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
tot (da f x) a = go (suc a)
tot : {m : ℕ} → D m → ℕ → ℕ
tot dl       a = suc a
tot-it : tot d zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))))
tot-it = refl
