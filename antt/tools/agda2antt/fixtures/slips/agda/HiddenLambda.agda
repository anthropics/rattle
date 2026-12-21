-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A definition WITHOUT a type signature, given as a λ that has hidden binders. Agda infers the type
-- and keeps the clause as written: no pattern but the enclosing module's parameters, and the λ on the
-- right. antt brings in a signature's hidden binders by itself, so printed 'λ h k x y. …' the names h
-- and k would bind x and y: the converter binds the λs on the left, down to the last one that its
-- signature keeps hidden (src/eta.rs).
module HiddenLambda where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- the index is what keeps a hidden argument hidden in the converter's signature
data Box : ℕ → Set where
  box : (n : ℕ) → Box n

unbox : {n : ℕ} → Box n → ℕ
unbox {n} _ = n

sumOfFive : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
sumOfFive a b c d e = plus a (plus b (plus c (plus d e)))

-- at the top level: no pattern at all
top = λ {h k : ℕ} (x : Box h) (y : Box k) → plus h (plus h k)

module M (firstLongParameter secondLongParameter : ℕ) where
  -- after a module's parameters, the hidden ones first
  first = λ {h k : ℕ} (x : Box h) (y : Box k) (z : ℕ) →
    plus firstLongParameter (plus secondLongParameter (plus h (plus h (plus k z))))

  -- a visible one with a DEPENDENT type between two hidden ones: all three move
  between = λ {h : ℕ} (x : Box h) {k : ℕ} (y : Box k) → plus (unbox x) (plus (unbox x) k)

  -- a visible one before the hidden one, and visible ones after it, which stay λs
  late = λ (x : ℕ) {h : ℕ} (b : Box h) (w : ℕ) → plus firstLongParameter (plus x (plus x (plus h w)))

  -- nothing determines u, which the converter's signature writes explicit, beside one that stays hidden
  loose = λ {u : ℕ} {h : ℕ} (x : Box h) → plus u (plus u h)

  -- nothing determines either: both are written explicit, plain λs are right, and the clause stays
  allLoose = λ {u v : ℕ} (z : ℕ) → plus u (plus u (plus v z))

  -- the λ names its variable as the module names a parameter
  shadow = λ {firstLongParameter : ℕ} (x : Box firstLongParameter) → plus firstLongParameter secondLongParameter

  -- a moved variable in head position
  applied = λ {h : ℕ} (g : Box h → ℕ) {k : ℕ} (y : Box k) (x : Box h) → plus (g x) k

  -- an instance argument, and one without a name
  inst = λ ⦃ b : Box (suc zero) ⦄ {h : ℕ} (x : Box h) → plus (unbox b) (plus h h)
  noName = λ {_ : ℕ} {h : ℕ} (x : Box h) → h

  -- one long call twice, of the module's parameters alone: the converter binds it by 'let', which then
  -- stands in front of what is left of the λ
  shared = λ {h : ℕ} (b : Box h) (z : ℕ) →
    plus (sumOfFive firstLongParameter secondLongParameter firstLongParameter secondLongParameter zero)
         (plus (sumOfFive firstLongParameter secondLongParameter firstLongParameter secondLongParameter zero)
               (plus h z))

  -- the last argument is bound and not used, and another term stands in its place
  passes = λ {h : ℕ} (b : Box h) (_ : ℕ) → late secondLongParameter b (suc h)

  -- nothing would be left on the right but a call short of its arguments: Agda stores that call alone
  short = λ {h : ℕ} → late secondLongParameter {h}

  -- all its λs move, and what is left is a call short of its arguments
  shortOf = λ {h : ℕ} → late secondLongParameter {suc h}
