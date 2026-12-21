-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Leonardo de Moura, Simon Hudon, Mario Carneiro
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Yury Kudryashov
-- Copyright (c) 2018 Patrick Massot. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Patrick Massot, Kevin Buzzard, Kim Morrison, Johan Commelin, Chris Hughes,
--   Johannes Hölzl, Yury Kudryashov
-- Copyright (c) 2015 Nathaniel Thomas. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Amelia Livingston, Jireh Loreaux
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
--   Frédéric Dupuis, Heather Macbeth
-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Amelia Livingston, Bryan Gin-ge Chen
-- Copyright (c) 2021 Eric Wieser. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Eric Wieser
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Basic.SetLike.Basic
import Mathlib.Order.Setoid.Basic
/-! Laws proved from laws, with no code of the types. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
set_option autoImplicit false
set_option linter.auxLemma false
universe u v w u1 u2 u3 u4 u5 u6

@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
open TrBase
attribute [-instance] Group.toDivisionMonoid AddGroup.toSubtractionMonoid DivisionMonoid.toDivInvOneMonoid SubtractionMonoid.toSubNegZeroMonoid
  Group.toCancelMonoid AddGroup.toAddCancelMonoid

local macro "invEq(" a:term ", " b:term ", " h:term ")" : term =>
  `(transLaw (symLaw (Monoid.mul_one ($a)⁻¹)) (transLaw (apLaw (($a)⁻¹ * ·) (symLaw $h)) (transLaw (symLaw (Monoid.mul_assoc ($a)⁻¹ $a $b))
      (transLaw (apLaw (· * $b) (Group.inv_mul_cancel $a)) (Monoid.one_mul $b)))))

local macro "negEq(" a:term ", " b:term ", " h:term ")" : term =>
  `(transLaw (symLaw (AddMonoid.add_zero (-($a)))) (transLaw (apLaw ((-($a)) + ·) (symLaw $h)) (transLaw (symLaw (AddMonoid.add_assoc (-($a)) $a $b))
      (transLaw (apLaw (· + $b) (AddGroup.neg_add_cancel $a)) (AddMonoid.zero_add $b)))))

theorem TrOv.Group.«toDivisionMonoid._proof_1» : type_of% @Group.toDivisionMonoid._proof_1.{u1} :=
  fun a => invEq(a⁻¹, a, Group.inv_mul_cancel a)

theorem TrOv.Group.«toDivisionMonoid._proof_2» : type_of% @Group.toDivisionMonoid._proof_2.{u1} :=
  fun a b => invEq(a * b, b⁻¹ * a⁻¹,
    transLaw (Monoid.mul_assoc a b (b⁻¹ * a⁻¹)) (transLaw (apLaw (a * ·) (transLaw (symLaw (Monoid.mul_assoc b b⁻¹ a⁻¹))
      (transLaw (apLaw (· * a⁻¹) (transLaw (apLaw (· * b⁻¹) (symLaw invEq(b⁻¹, b, Group.inv_mul_cancel b))) (Group.inv_mul_cancel b⁻¹))) (Monoid.one_mul a⁻¹))))
      (transLaw (apLaw (· * a⁻¹) (symLaw invEq(a⁻¹, a, Group.inv_mul_cancel a))) (Group.inv_mul_cancel a⁻¹))))

theorem TrOv.Group.«toDivisionMonoid._proof_3» : type_of% @Group.toDivisionMonoid._proof_3.{u1} :=
  fun a b h => invEq(a, b, h)

theorem TrOv.DivisionMonoid.«toDivInvOneMonoid._proof_1» : type_of% @DivisionMonoid.toDivInvOneMonoid._proof_1.{u1} :=
  fun {α} _ => transLaw (symLaw (Monoid.mul_one (1 : α)⁻¹)) (transLaw (apLaw ((1 : α)⁻¹ * ·) (symLaw (DivisionMonoid.inv_inv (1 : α))))
    (transLaw (symLaw (DivisionMonoid.mul_inv_rev (1 : α)⁻¹ (1 : α))) (transLaw (apLaw Inv.inv (Monoid.mul_one (1 : α)⁻¹)) (DivisionMonoid.inv_inv (1 : α)))))

theorem TrOv.Monoid.«toMulAction._proof_1» : type_of% @Monoid.toMulAction._proof_1.{u1} :=
  fun _ _ => Monoid.mul_assoc

theorem TrOv.Monoid.«toMulAction._proof_2» : type_of% @Monoid.toMulAction._proof_2.{u1} :=
  fun _ _ => Monoid.one_mul
