






































               (plus h z))
         (plus (sumOfFive firstLongParameter secondLongParameter firstLongParameter secondLongParameter zero)
    plus (sumOfFive firstLongParameter secondLongParameter firstLongParameter secondLongParameter zero)
    plus firstLongParameter (plus firstLongParameter (plus secondLongParameter h))
    plus firstLongParameter (plus secondLongParameter (plus h (plus h (plus k z))))
  -- a hidden one that the signature writes explicit, AFTER the last one that it keeps: it stays a plain λ
  -- a moved variable in head position
  -- a MOVED variable named like a module parameter
  -- a visible one before the hidden one, and visible ones after it, which stay λs
  -- a visible one with a DEPENDENT type between two hidden ones: all three move
  -- after a module's parameters, the hidden ones first
  -- all its λs move, and what is left is a call short of its arguments
  -- an instance argument, and one without a name
  -- nothing determines either: both are written explicit, plain λs are right, and the clause stays
  -- nothing determines u, which the converter's signature writes explicit, beside one that stays hidden
  -- nothing is left of the λ
  -- nothing would be left on the right but a call short of its arguments: Agda stores that call alone
  -- one long call twice, of the module's parameters alone: the converter binds it by 'let', which then
  -- stands in front of what is left of the λ
  -- the last argument is bound and not used, and another term stands in its place
  -- the λ names its variable as the module names a parameter
  allLoose = λ {u v : ℕ} (z : ℕ) → plus u (plus u (plus v z))
  applied = λ {h : ℕ} (g : Box h → ℕ) {k : ℕ} (y : Box k) (x : Box h) → plus (g x) k
  between = λ {h : ℕ} (x : Box h) {k : ℕ} (y : Box k) → plus (unbox x) (plus (unbox x) k)
  box : (n : ℕ) → Box n
  first = λ {h k : ℕ} (x : Box h) (y : Box k) (z : ℕ) →
  inst = λ ⦃ b : Box (suc zero) ⦄ {h : ℕ} (x : Box h) → plus (unbox b) (plus h h)
  late = λ (x : ℕ) {h : ℕ} (b : Box h) (w : ℕ) → plus firstLongParameter (plus x (plus x (plus h w)))
  loose = λ {u : ℕ} {h : ℕ} (x : Box h) → plus u (plus u h)
  noName = λ {_ : ℕ} {h : ℕ} (x : Box h) → h
  passes = λ {h : ℕ} (b : Box h) (_ : ℕ) → late secondLongParameter b (suc h)
  shadow = λ {firstLongParameter : ℕ} (x : Box firstLongParameter) → plus firstLongParameter secondLongParameter
  shadowMoved = λ {firstLongParameter : ℕ} {h : ℕ} (x : Box h) →
  shared = λ {h : ℕ} (b : Box h) (z : ℕ) →
  short = λ {h : ℕ} → late secondLongParameter {h}
  shortOf = λ {h : ℕ} → late secondLongParameter {suc h}
  trailing = λ {h : ℕ} (x : Box h) {u : ℕ} (z : ℕ) → plus h (plus h (plus u (plus u (plus u z))))
  whole = λ {h : ℕ} → box h
-- A definition WITHOUT a type signature, given as a λ that has hidden binders. Agda infers the type
-- and k would bind x and y: the converter binds the λs on the left, down to the last one that its
-- and keeps the clause as written: no pattern but the enclosing module's parameters, and the λ on the
-- at the top level: no pattern at all
-- Copyright 2026 Anthropic PBC
-- right. antt brings in a signature's hidden binders by itself, so printed 'λ h k x y. …' the names h
-- signature keeps hidden (src/eta.rs).
-- SPDX-License-Identifier: Apache-2.0
-- the index is what keeps a hidden argument hidden in the converter's signature
allLoose-is : M.allLoose one two {three} {four} five ≡ plus six (plus four five)
allLoose-is = refl
applied-is : M.applied one two unbox (box four) (box three) ≡ seven
applied-is = refl
between-is : M.between one two (box three) (box four) ≡ plus six four
between-is = refl
data Box : ℕ → Set where
first-is : M.first one two (box three) (box four) five ≡ plus three (plus six (plus four five))
first-is = refl
five  = suc four
four  = suc three
inst-is : M.inst one two ⦃ box one ⦄ (box three) ≡ seven
inst-is = refl
late-is : M.late one two three (box four) five ≡ plus one (plus six (plus four five))
late-is = refl
loose-is : M.loose one two {three} (box four) ≡ plus six four
loose-is = refl
module HiddenLambda where
module M (firstLongParameter secondLongParameter : ℕ) where
noName-is : M.noName one two {six} (box four) ≡ four
noName-is = refl
one   = suc zero
one two three four five six seven : ℕ
open import Base
passes-is : M.passes one two (box three) six ≡ plus one (plus four (plus three four))
passes-is = refl
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero    n = n
seven = suc six
shadow-is : M.shadow one two (box five) ≡ seven
shadow-is = refl
shadowMoved-is : M.shadowMoved one two {five} (box three) ≡ plus (plus five five) five
shadowMoved-is = refl
shared-is : M.shared one two (box three) four ≡ plus (plus six six) (plus three four)
shared-is = refl
short-is : M.short one two (box three) five ≡ plus one (plus four (plus three five))
short-is = refl
shortOf-is : M.shortOf one two {three} (box four) five ≡ plus one (plus four (plus four five))
shortOf-is = refl
six   = suc five
sumOfFive : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
sumOfFive a b c d e = plus a (plus b (plus c (plus d e)))
three = suc two
top = λ {h k : ℕ} (x : Box h) (y : Box k) → plus h (plus h k)
top-is : top (box three) (box four) ≡ plus six four
top-is = refl
trailing-is : M.trailing one two (box three) {four} five ≡ plus six (plus (plus six six) five)
trailing-is = refl
two   = suc one
unbox : {n : ℕ} → Box n → ℕ
unbox {n} _ = n
whole-is : M.whole one two {three} ≡ box three
whole-is = refl
