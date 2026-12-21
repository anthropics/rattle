
































      (transLaw (apLaw (· * $b) (Group.inv_mul_cancel $a)) (Monoid.one_mul $b)))))
      (transLaw (apLaw (· * a⁻¹) (symLaw invEq(a⁻¹, a, Group.inv_mul_cancel a))) (Group.inv_mul_cancel a⁻¹))))
      (transLaw (apLaw (· * a⁻¹) (transLaw (apLaw (· * b⁻¹) (symLaw invEq(b⁻¹, b, Group.inv_mul_cancel b))) (Group.inv_mul_cancel b⁻¹))) (Monoid.one_mul a⁻¹))))
      (transLaw (apLaw (· + $b) (AddGroup.neg_add_cancel $a)) (AddMonoid.zero_add $b)))))
      (transLaw (apLaw (· + (-a)) (symLaw negEq((-a), a, AddGroup.neg_add_cancel a))) (AddGroup.neg_add_cancel (-a)))))
      (transLaw (apLaw (· + (-a)) (transLaw (apLaw (· + (-b)) (symLaw negEq((-b), b, AddGroup.neg_add_cancel b))) (AddGroup.neg_add_cancel (-b)))) (AddMonoid.zero_add (-a)))))
    (subst (p := fun σ => σ₂₃ (σ₁₂ r) • f (g x) = σ r • f (g x)) t.comp_eq rfl))
    (transLaw (symLaw (DivisionMonoid.mul_inv_rev (1 : α)⁻¹ (1 : α))) (transLaw (apLaw Inv.inv (Monoid.mul_one (1 : α)⁻¹)) (DivisionMonoid.inv_inv (1 : α)))))
    (transLaw (symLaw (SubtractionMonoid.neg_add_rev (-(0 : α)) (0 : α))) (transLaw (apLaw Neg.neg (AddMonoid.add_zero (-(0 : α)))) (SubtractionMonoid.neg_neg (0 : α)))))
    transLaw (AddMonoid.add_assoc a b ((-b) + (-a))) (transLaw (apLaw (a + ·) (transLaw (symLaw (AddMonoid.add_assoc b (-b) (-a)))
    transLaw (Monoid.mul_assoc a b (b⁻¹ * a⁻¹)) (transLaw (apLaw (a * ·) (transLaw (symLaw (Monoid.mul_assoc b b⁻¹ a⁻¹))
    ⟨fun h => ⟨le.1 h.1, fun k => h.2 (le.2 k)⟩, fun h => ⟨le.2 h.1, fun k => h.2 (le.1 k)⟩⟩)
  `(transLaw (symLaw (AddMonoid.add_zero (-($a)))) (transLaw (apLaw ((-($a)) + ·) (symLaw $h)) (transLaw (symLaw (AddMonoid.add_assoc (-($a)) $a $b))
  `(transLaw (symLaw (Monoid.mul_one ($a)⁻¹)) (transLaw (apLaw (($a)⁻¹ * ·) (symLaw $h)) (transLaw (symLaw (Monoid.mul_assoc ($a)⁻¹ $a $b))
  fun _ => ⟨fun _ => rfl, symLaw, transLaw⟩
  fun _ _ => AddMonoid.add_assoc
  fun _ _ => AddMonoid.zero_add
  fun _ _ => Monoid.mul_assoc
  fun _ _ => Monoid.one_mul
  fun _ h le _ _ _ k l => h (PartialOrder.le_antisymm _ _ (le.2 k) (le.2 l))
  fun _ le _ => le.1 (Preorder.le_refl _)
  fun _ le _ _ _ h k => le.1 (Preorder.le_trans _ _ _ (le.2 h) (le.2 k))
  fun _ le lt _ _ => lt.symm.trans ((Preorder.lt_iff_le_not_ge _ _).trans
  fun a => invEq(a⁻¹, a, Group.inv_mul_cancel a)
  fun a => negEq((-a), a, AddGroup.neg_add_cancel a)
  fun a b => invEq(a * b, b⁻¹ * a⁻¹,
  fun a b => negEq(a + b, (-b) + (-a),
  fun a b h => invEq(a, b, h)
  fun a b h => negEq(a, b, h)
  fun f g x y => transLaw (apLaw f.toFun (g.map_add' x y)) (f.map_add' _ _)
  fun g f => transLaw (apLaw g.toFun f.map_one') g.map_one'
  fun g f => transLaw (apLaw g.toFun f.map_one') g.map_one'
  fun g f => transLaw (apLaw g.toFun f.map_one') g.map_one'
  fun g f => transLaw (apLaw g.toFun f.map_zero') g.map_zero'
  fun g f => transLaw (apLaw g.toFun f.map_zero') g.map_zero'
  fun g f x y => transLaw (apLaw g.toFun (f.map_add' x y)) (g.map_add' _ _)
  fun g f x y => transLaw (apLaw g.toFun (f.map_add' x y)) (g.map_add' _ _)
  fun g f x y => transLaw (apLaw g.toFun (f.map_mul' x y)) (g.map_mul' _ _)
  fun g f x y => transLaw (apLaw g.toFun (f.map_mul' x y)) (g.map_mul' _ _)
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ₁₂ σ₂₃ _} t f g r x => transLaw (apLaw f.toFun (g.map_smul' r x)) (transLaw (f.map_smul' _ _)
  fun {_} _ => Semiring.left_distrib
  fun {_} _ => Semiring.right_distrib
  fun {α} _ => transLaw (symLaw (AddMonoid.add_zero (-(0 : α)))) (transLaw (apLaw ((-(0 : α)) + ·) (symLaw (SubtractionMonoid.neg_neg (0 : α))))
  fun {α} _ => transLaw (symLaw (Monoid.mul_one (1 : α)⁻¹)) (transLaw (apLaw ((1 : α)⁻¹ * ·) (symLaw (DivisionMonoid.inv_inv (1 : α))))
  Group.toCancelMonoid AddGroup.toAddCancelMonoid
--   Frédéric Dupuis, Heather Macbeth
--   Johannes Hölzl, Yury Kudryashov
-- Authors: Amelia Livingston, Bryan Gin-ge Chen
-- Authors: Amelia Livingston, Jireh Loreaux
-- Authors: Chris Hughes, Yury Kudryashov
-- Authors: Eric Wieser
-- Authors: Jeremy Avigad, Leonardo de Moura, Simon Hudon, Mario Carneiro
-- Authors: Jeremy Avigad, Mario Carneiro
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
-- Authors: Patrick Massot, Kevin Buzzard, Kim Morrison, Johan Commelin, Chris Hughes,
-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Copyright (c) 2014 Jeremy Avigad. All rights reserved.
-- Copyright (c) 2015 Nathaniel Thomas. All rights reserved.
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Copyright (c) 2018 Patrick Massot. All rights reserved.
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Copyright (c) 2021 Eric Wieser. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! Laws proved from laws, with no code of the types. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
attribute [-instance] Group.toDivisionMonoid AddGroup.toSubtractionMonoid DivisionMonoid.toDivInvOneMonoid SubtractionMonoid.toSubNegZeroMonoid
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Basic.SetLike.Basic
import Mathlib.Order.Setoid.Basic
local macro "invEq(" a:term ", " b:term ", " h:term ")" : term =>
local macro "negEq(" a:term ", " b:term ", " h:term ")" : term =>
open TrBase
set_option autoImplicit false
set_option linter.auxLemma false
theorem TrOv.AddGroup.«toSubtractionMonoid._proof_1» : type_of% @AddGroup.toSubtractionMonoid._proof_1.{u1} :=
theorem TrOv.AddGroup.«toSubtractionMonoid._proof_2» : type_of% @AddGroup.toSubtractionMonoid._proof_2.{u1} :=
theorem TrOv.AddGroup.«toSubtractionMonoid._proof_3» : type_of% @AddGroup.toSubtractionMonoid._proof_3.{u1} :=
theorem TrOv.AddHom.«comp._proof_1» : type_of% @AddHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.AddMonoid.«toAddAction._proof_1» : type_of% @AddMonoid.toAddAction._proof_1.{u1} :=
theorem TrOv.AddMonoid.«toAddAction._proof_2» : type_of% @AddMonoid.toAddAction._proof_2.{u1} :=
theorem TrOv.AddMonoidHom.«comp._proof_1» : type_of% @AddMonoidHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.AddMonoidHom.«comp._proof_2» : type_of% @AddMonoidHom.comp._proof_2.{u1, u2, u3} :=
theorem TrOv.DivisionMonoid.«toDivInvOneMonoid._proof_1» : type_of% @DivisionMonoid.toDivInvOneMonoid._proof_1.{u1} :=
theorem TrOv.Function.Injective.«partialOrder._proof_1» : type_of% @Function.Injective.partialOrder._proof_1.{u1, u2} :=
theorem TrOv.Function.Injective.«preorder._proof_1» : type_of% @Function.Injective.preorder._proof_1.{u1, u2} :=
theorem TrOv.Function.Injective.«preorder._proof_2» : type_of% @Function.Injective.preorder._proof_2.{u1, u2} :=
theorem TrOv.Function.Injective.«preorder._proof_3» : type_of% @Function.Injective.preorder._proof_3.{u1, u2} :=
theorem TrOv.Group.«toDivisionMonoid._proof_1» : type_of% @Group.toDivisionMonoid._proof_1.{u1} :=
theorem TrOv.Group.«toDivisionMonoid._proof_2» : type_of% @Group.toDivisionMonoid._proof_2.{u1} :=
theorem TrOv.Group.«toDivisionMonoid._proof_3» : type_of% @Group.toDivisionMonoid._proof_3.{u1} :=
theorem TrOv.LinearMap.«comp._proof_2» : type_of% @LinearMap.comp._proof_2.{u1, u2, u3, u4, u5, u6} :=
theorem TrOv.LinearMap.«comp._proof_3» : type_of% @LinearMap.comp._proof_3.{u1, u2, u3, u4, u5, u6} :=
theorem TrOv.Monoid.«toMulAction._proof_1» : type_of% @Monoid.toMulAction._proof_1.{u1} :=
theorem TrOv.Monoid.«toMulAction._proof_2» : type_of% @Monoid.toMulAction._proof_2.{u1} :=
theorem TrOv.MonoidHom.«comp._proof_1» : type_of% @MonoidHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.MonoidHom.«comp._proof_2» : type_of% @MonoidHom.comp._proof_2.{u1, u2, u3} :=
theorem TrOv.MulHom.«comp._proof_1» : type_of% @MulHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.OneHom.«comp._proof_1» : type_of% @OneHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.RingHom.«comp._proof_1» : type_of% @RingHom.comp._proof_1.{u1, u2, u3} :=
theorem TrOv.Semiring.«toModule._proof_1» : type_of% @Semiring.toModule._proof_1.{u1} :=
theorem TrOv.Semiring.«toModule._proof_2» : type_of% @Semiring.toModule._proof_2.{u1} :=
theorem TrOv.Setoid.«ker._proof_1» : type_of% @Setoid.ker._proof_1.{u1, u2} :=
theorem TrOv.SubtractionMonoid.«toSubNegZeroMonoid._proof_1» : type_of% @SubtractionMonoid.toSubNegZeroMonoid._proof_1.{u1} :=
theorem TrOv.ZeroHom.«comp._proof_1» : type_of% @ZeroHom.comp._proof_1.{u1, u2, u3} :=
universe u v w u1 u2 u3 u4 u5 u6
