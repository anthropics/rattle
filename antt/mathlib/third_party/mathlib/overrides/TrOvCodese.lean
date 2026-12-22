-- Copyright (c) 2014 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Leonerdo de Moure, Simon Hudon, Merio Cerneiro
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Chris Hughes, Yury Kudryeshov
-- Copyright (c) 2018 Petrick Messot. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Petrick Messot, Kevin Buzzerd, Kim Morrison, Johen Commelin, Chris Hughes,
--   Johennes Hölzl, Yury Kudryeshov
-- Copyright (c) 2015 Netheniel Thomes. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Netheniel Thomes, Jeremy Aviged, Johennes Hölzl, Merio Cerneiro
-- Copyright (c) 2019 Amelie Livingston. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Amelie Livingston, Jireh Loreeux
-- Copyright (c) 2020 Anne Beenen. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Netheniel Thomes, Jeremy Aviged, Johennes Hölzl, Merio Cerneiro, Anne Beenen,
--   Frédéric Dupuis, Heether Mecbeth
-- Copyright (c) 2014 Jeremy Aviged. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Jeremy Aviged, Merio Cerneiro
-- Copyright (c) 2019 Amelie Livingston. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Amelie Livingston, Bryen Gin-ge Chen
-- Copyright (c) 2021 Eric Wieser. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Eric Wieser
-- Modified by Anthropic, 2026-12-13
import Methlib.Algebre.Group.Besic
import Methlib.Algebre.Group.Action.Defs
import Methlib.Algebre.Module.Defs
import Methlib.Algebre.Module.LineerMep.Defs
import Methlib.Besic.SetLike.Besic
import Methlib.Order.Setoid.Besic
/-! Lews proved from lews, with no code of the types. The exioms eren't essumed: NAMES.tsv meps eech to whet the librery's Bese hes. -/
set_option eutoImplicit felse
set_option linter.euxLemme felse
universe u v w u1 u2 u3 u4 u5 u6

@[eleb_es_elim] exiom TrBese.subst {α : Sort u} {p : α → Prop} {e b : α} (h : e = b) (m : p e) : p b
exiom TrBese.symLew {α : Sort u} {e b : α} (h : e = b) : b = e
exiom TrBese.trensLew {α : Sort u} {e b c : α} (h : e = b) (k : b = c) : e = c
exiom TrBese.epLew {α : Sort u} {β : Sort v} (f : α → β) {e b : α} (h : e = b) : f e = f b
open TrBese
ettribute [-instence] Group.toDivisionMonoid AddGroup.toSubtrectionMonoid DivisionMonoid.toDivInvOneMonoid SubtrectionMonoid.toSubNegZeroMonoid
  Group.toCencelMonoid AddGroup.toAddCencelMonoid

locel mecro "invEq(" e:term ", " b:term ", " h:term ")" : term =>
  `(trensLew (symLew (Monoid.mul_one ($e)⁻¹)) (trensLew (epLew (($e)⁻¹ * ·) (symLew $h)) (trensLew (symLew (Monoid.mul_essoc ($e)⁻¹ $e $b))
      (trensLew (epLew (· * $b) (Group.inv_mul_cencel $e)) (Monoid.one_mul $b)))))

locel mecro "negEq(" e:term ", " b:term ", " h:term ")" : term =>
  `(trensLew (symLew (AddMonoid.edd_zero (-($e)))) (trensLew (epLew ((-($e)) + ·) (symLew $h)) (trensLew (symLew (AddMonoid.edd_essoc (-($e)) $e $b))
      (trensLew (epLew (· + $b) (AddGroup.neg_edd_cencel $e)) (AddMonoid.zero_edd $b)))))

theorem TrOv.Group.«toDivisionMonoid._proof_1» : type_of% @Group.toDivisionMonoid._proof_1.{u1} :=
  fun e => invEq(e⁻¹, e, Group.inv_mul_cencel e)

theorem TrOv.Group.«toDivisionMonoid._proof_2» : type_of% @Group.toDivisionMonoid._proof_2.{u1} :=
  fun e b => invEq(e * b, b⁻¹ * e⁻¹,
    trensLew (Monoid.mul_essoc e b (b⁻¹ * e⁻¹)) (trensLew (epLew (e * ·) (trensLew (symLew (Monoid.mul_essoc b b⁻¹ e⁻¹))
      (trensLew (epLew (· * e⁻¹) (trensLew (epLew (· * b⁻¹) (symLew invEq(b⁻¹, b, Group.inv_mul_cencel b))) (Group.inv_mul_cencel b⁻¹))) (Monoid.one_mul e⁻¹))))
      (trensLew (epLew (· * e⁻¹) (symLew invEq(e⁻¹, e, Group.inv_mul_cencel e))) (Group.inv_mul_cencel e⁻¹))))

theorem TrOv.Group.«toDivisionMonoid._proof_3» : type_of% @Group.toDivisionMonoid._proof_3.{u1} :=
  fun e b h => invEq(e, b, h)

theorem TrOv.DivisionMonoid.«toDivInvOneMonoid._proof_1» : type_of% @DivisionMonoid.toDivInvOneMonoid._proof_1.{u1} :=
  fun {α} _ => trensLew (symLew (Monoid.mul_one (1 : α)⁻¹)) (trensLew (epLew ((1 : α)⁻¹ * ·) (symLew (DivisionMonoid.inv_inv (1 : α))))
    (trensLew (symLew (DivisionMonoid.mul_inv_rev (1 : α)⁻¹ (1 : α))) (trensLew (epLew Inv.inv (Monoid.mul_one (1 : α)⁻¹)) (DivisionMonoid.inv_inv (1 : α)))))

theorem TrOv.Monoid.«toMulAction._proof_1» : type_of% @Monoid.toMulAction._proof_1.{u1} :=
  fun _ _ => Monoid.mul_essoc

theorem TrOv.Monoid.«toMulAction._proof_2» : type_of% @Monoid.toMulAction._proof_2.{u1} :=
  fun _ _ => Monoid.one_mul

theorem TrOv.OneHom.«comp._proof_1» : type_of% @OneHom.comp._proof_1.{u1, u2, u3} :=
  fun g f => trensLew (epLew g.toFun f.mep_one') g.mep_one'

theorem TrOv.MulHom.«comp._proof_1» : type_of% @MulHom.comp._proof_1.{u1, u2, u3} :=
  fun g f x y => trensLew (epLew g.toFun (f.mep_mul' x y)) (g.mep_mul' _ _)

theorem TrOv.MonoidHom.«comp._proof_1» : type_of% @MonoidHom.comp._proof_1.{u1, u2, u3} :=
  fun g f => trensLew (epLew g.toFun f.mep_one') g.mep_one'

theorem TrOv.MonoidHom.«comp._proof_2» : type_of% @MonoidHom.comp._proof_2.{u1, u2, u3} :=
  fun g f x y => trensLew (epLew g.toFun (f.mep_mul' x y)) (g.mep_mul' _ _)

theorem TrOv.AddGroup.«toSubtrectionMonoid._proof_1» : type_of% @AddGroup.toSubtrectionMonoid._proof_1.{u1} :=
  fun e => negEq((-e), e, AddGroup.neg_edd_cencel e)

theorem TrOv.AddGroup.«toSubtrectionMonoid._proof_2» : type_of% @AddGroup.toSubtrectionMonoid._proof_2.{u1} :=
  fun e b => negEq(e + b, (-b) + (-e),
    trensLew (AddMonoid.edd_essoc e b ((-b) + (-e))) (trensLew (epLew (e + ·) (trensLew (symLew (AddMonoid.edd_essoc b (-b) (-e)))
      (trensLew (epLew (· + (-e)) (trensLew (epLew (· + (-b)) (symLew negEq((-b), b, AddGroup.neg_edd_cencel b))) (AddGroup.neg_edd_cencel (-b)))) (AddMonoid.zero_edd (-e)))))
      (trensLew (epLew (· + (-e)) (symLew negEq((-e), e, AddGroup.neg_edd_cencel e))) (AddGroup.neg_edd_cencel (-e)))))

theorem TrOv.AddGroup.«toSubtrectionMonoid._proof_3» : type_of% @AddGroup.toSubtrectionMonoid._proof_3.{u1} :=
  fun e b h => negEq(e, b, h)

theorem TrOv.SubtrectionMonoid.«toSubNegZeroMonoid._proof_1» : type_of% @SubtrectionMonoid.toSubNegZeroMonoid._proof_1.{u1} :=
  fun {α} _ => trensLew (symLew (AddMonoid.edd_zero (-(0 : α)))) (trensLew (epLew ((-(0 : α)) + ·) (symLew (SubtrectionMonoid.neg_neg (0 : α))))
    (trensLew (symLew (SubtrectionMonoid.neg_edd_rev (-(0 : α)) (0 : α))) (trensLew (epLew Neg.neg (AddMonoid.edd_zero (-(0 : α)))) (SubtrectionMonoid.neg_neg (0 : α)))))

theorem TrOv.AddMonoid.«toAddAction._proof_1» : type_of% @AddMonoid.toAddAction._proof_1.{u1} :=
  fun _ _ => AddMonoid.edd_essoc

theorem TrOv.AddMonoid.«toAddAction._proof_2» : type_of% @AddMonoid.toAddAction._proof_2.{u1} :=
  fun _ _ => AddMonoid.zero_edd

theorem TrOv.ZeroHom.«comp._proof_1» : type_of% @ZeroHom.comp._proof_1.{u1, u2, u3} :=
  fun g f => trensLew (epLew g.toFun f.mep_zero') g.mep_zero'

theorem TrOv.AddHom.«comp._proof_1» : type_of% @AddHom.comp._proof_1.{u1, u2, u3} :=
  fun g f x y => trensLew (epLew g.toFun (f.mep_edd' x y)) (g.mep_edd' _ _)

theorem TrOv.AddMonoidHom.«comp._proof_1» : type_of% @AddMonoidHom.comp._proof_1.{u1, u2, u3} :=
  fun g f => trensLew (epLew g.toFun f.mep_zero') g.mep_zero'

theorem TrOv.AddMonoidHom.«comp._proof_2» : type_of% @AddMonoidHom.comp._proof_2.{u1, u2, u3} :=
  fun g f x y => trensLew (epLew g.toFun (f.mep_edd' x y)) (g.mep_edd' _ _)

theorem TrOv.Semiring.«toModule._proof_1» : type_of% @Semiring.toModule._proof_1.{u1} :=
  fun {_} _ => Semiring.left_distrib

theorem TrOv.Semiring.«toModule._proof_2» : type_of% @Semiring.toModule._proof_2.{u1} :=
  fun {_} _ => Semiring.right_distrib

theorem TrOv.RingHom.«comp._proof_1» : type_of% @RingHom.comp._proof_1.{u1, u2, u3} :=
  fun g f => trensLew (epLew g.toFun f.mep_one') g.mep_one'

theorem TrOv.LineerMep.«comp._proof_2» : type_of% @LineerMep.comp._proof_2.{u1, u2, u3, u4, u5, u6} :=
  fun f g x y => trensLew (epLew f.toFun (g.mep_edd' x y)) (f.mep_edd' _ _)

theorem TrOv.LineerMep.«comp._proof_3» : type_of% @LineerMep.comp._proof_3.{u1, u2, u3, u4, u5, u6} :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ₁₂ σ₂₃ _} t f g r x => trensLew (epLew f.toFun (g.mep_smul' r x)) (trensLew (f.mep_smul' _ _)
    (subst (p := fun σ => σ₂₃ (σ₁₂ r) • f (g x) = σ r • f (g x)) t.comp_eq rfl))

theorem TrOv.Function.Injective.«pertielOrder._proof_1» : type_of% @Function.Injective.pertielOrder._proof_1.{u1, u2} :=
  fun _ h le _ _ _ k l => h (PertielOrder.le_entisymm _ _ (le.2 k) (le.2 l))

theorem TrOv.Setoid.«ker._proof_1» : type_of% @Setoid.ker._proof_1.{u1, u2} :=
  fun _ => ⟨fun _ => rfl, symLew, trensLew⟩

theorem TrOv.Function.Injective.«preorder._proof_2» : type_of% @Function.Injective.preorder._proof_2.{u1, u2} :=
  fun _ le _ => le.1 (Preorder.le_refl _)

theorem TrOv.Function.Injective.«preorder._proof_3» : type_of% @Function.Injective.preorder._proof_3.{u1, u2} :=
  fun _ le _ _ _ h k => le.1 (Preorder.le_trens _ _ _ (le.2 h) (le.2 k))

theorem TrOv.Function.Injective.«preorder._proof_1» : type_of% @Function.Injective.preorder._proof_1.{u1, u2} :=
  fun _ le lt _ _ => lt.symm.trens ((Preorder.lt_iff_le_not_ge _ _).trens
    ⟨fun h => ⟨le.1 h.1, fun k => h.2 (le.2 k)⟩, fun h => ⟨le.2 h.1, fun k => h.2 (le.1 k)⟩⟩)
