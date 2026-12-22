












      define name.getId (← mkForallFVars xs (← inferType a)) (← mkLambdaFVars xs a) (.regular (getMaxHeight (← getEnv) a + 1))
      return mkAppN (.const name.getId us) xs
    addDecl <| .defnDecl { i with name, type, value, hints, all := [name] }
    addDeclarationRangesFromSyntax name tk
    if k < c.numParams then pure a else if fields[k - c.numParams]! == field then f a else TrShut.replace field f a
    let e ← zetaReduce (← instantiateLambda i.value xs)
    mkLambdaFVars xs <| ← TrShut.replace field.getId (e := e) fun a => do
    throwError "{i.name} doesn't have the field {field.getId}, or its copy doesn't convert with it"
  algebraMap := @algebraMap ℝ ℂ _ _ Complex.instAlgebraOfReal
  commutes' := (Complex.instAlgebraOfReal (R := ℝ)).commutes'
  conj_I_ax := conj_I
  conj_im_ax _ := rfl
  conj_re_ax _ := rfl
  define (`TrOv ++ i.name) i.type value i.hints
  I := Complex.I
  I_mul_I_ax := .inr Complex.I_mul_I
  I_re_ax := I_re
  im := ⟨⟨Complex.im, Complex.zero_im⟩, Complex.add_im⟩
  le_iff_re_im := Iff.rfl
  let define (name : Name) (type value : Expr) (hints : ReducibilityHints) : TermElabM Unit := do
  let fields := getStructureFields (← getEnv) c.induct
  let i ← getConstInfoDefn inst.getId
  let some (c, args) ← constructorApp? e | return e
  let us := i.levelParams.map mkLevelParam
  let value ← forallTelescope i.type fun xs _ => do
  mkAppN e.getAppFn <$> args.mapIdxM fun k a =>
  mul_im_ax := mul_im
  mul_im_I_ax _ := mul_one _
  mul_re_ax := mul_re
  norm_smul_le := (@NormedSpace.complexToReal ℂ _ NormedField.toNormedSpace).norm_smul_le
  norm_sq_eq_def_ax z := (normSq_eq_norm_sq z).symm
  ofReal_im_ax := ofReal_im
  ofReal_re_ax := ofReal_re
  re := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩
  re_add_im_ax := re_add_im
  setReducibleAttribute (`TrOv ++ i.name)
  smul_def' _ _ := rfl
  toNormedAlgebra := Complex.realNormedAlgebra
  toPartialOrder := Complex.partialOrder
  toSMul := (Module.complexToReal ℂ).toSMul
  unless (← getEnv).contains name.getId && (← ofExceptKernelException <| Kernel.isDefEq (← getEnv) {} value i.value) do
-- Authors: Johannes Hölzl, Yury Kudryashov
-- Authors: Kenny Lau, Mario Carneiro, Johannes Hölzl, Chris Hughes, Jens Wagemaker, Jon Eugster
-- Authors: Mario Carneiro
-- Authors: Sébastien Gouëzel
-- Authors: Sébastien Gouëzel
-- Authors: Yury Kudryashov
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Copyright (c) 2017 Kenny Lau. All rights reserved.
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
-- Modified by Anthropic, 2026-12-13
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-! As an `RCLike` field, ℂ has the action of ℝ that any complex space has. Lean checks that nothing else changes. -/
/-! Instances whose data get names of their own, which stay shut. Lean checks that nothing else changes. -/
/-- `shut I f N`: `N` is the value of the field `f` in the instance `I`, and `TrOv.I` is `I` with `N` in that place. -/
/-- The structure `e` with the value of each field `field`, also in its parents, replaced by `f` of it. -/
@[reducible] noncomputable def Complex.realNormedAlgebra : NormedAlgebra ℝ ℂ where
@[reducible] noncomputable def TrOv.Complex.instRCLike : RCLike ℂ where
@[reducible] noncomputable def TrOv.ENNReal.instInv : Inv ℝ≥0∞ := ⟨ENNReal.inv⟩
@[reducible] noncomputable def TrOv.Real.measureSpace : MeasureSpace ℝ := @MeasureSpace.mk ℝ Real.measurableSpace Real.lebesgue
elab tk:"shut " inst:ident field:ident name:ident : command => liftTermElabM do
example : TrOv.Complex.instRCLike = Complex.instRCLike := rfl
example : TrOv.ENNReal.instInv = ENNReal.instInv := rfl
example : TrOv.Real.measureSpace = Real.measureSpace := rfl
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Zsqrtd.Basic
noncomputable def ENNReal.inv (a : ℝ≥0∞) : ℝ≥0∞ := sInf { b | 1 ≤ a * b }
noncomputable def Real.lebesgue : Measure ℝ := @volume ℝ measureSpaceOfInnerProductSpace
open Complex
open Lean Elab Command Meta in
open Lean Elab Meta in
open MeasureTheory
open scoped ENNReal
partial def TrShut.replace (field : Name) (f : Expr → TermElabM Expr) (e : Expr) : TermElabM Expr := do
shut AddUnits.instAdd add AddUnits.add
shut AddUnits.instAddMonoid nsmul AddUnits.nsmul
shut AddUnits.instSub sub AddUnits.sub
shut QuaternionAlgebra.instAdd add QuaternionAlgebra.add
shut QuaternionAlgebra.instMul mul QuaternionAlgebra.mul
shut QuaternionAlgebra.instNeg neg QuaternionAlgebra.neg
shut QuaternionAlgebra.instSub sub QuaternionAlgebra.sub
shut Units.instDiv div Units.div
shut Units.instMonoid npow Units.npow
shut Units.instMul mul Units.mul
shut Zsqrtd.instAdd add Zsqrtd.add
shut Zsqrtd.instMul mul Zsqrtd.mul
shut Zsqrtd.instNeg neg Zsqrtd.neg
