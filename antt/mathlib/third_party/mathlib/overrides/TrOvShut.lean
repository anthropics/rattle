-- Copyright (c) 2017 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Mario Carneiro, Johannes Hölzl, Chris Hughes, Jens Wagemaker, Jon Eugster
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Yury Kudryashov
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Modified by Anthropic, 2026-12-13
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Zsqrtd.Basic
/-! Instances whose data get names of their own, which stay shut. Lean checks that nothing else changes. -/
open MeasureTheory
open scoped ENNReal

noncomputable def Real.lebesgue : Measure ℝ := @volume ℝ measureSpaceOfInnerProductSpace

@[reducible] noncomputable def TrOv.Real.measureSpace : MeasureSpace ℝ := @MeasureSpace.mk ℝ Real.measurableSpace Real.lebesgue

example : TrOv.Real.measureSpace = Real.measureSpace := rfl

noncomputable def ENNReal.inv (a : ℝ≥0∞) : ℝ≥0∞ := sInf { b | 1 ≤ a * b }

@[reducible] noncomputable def TrOv.ENNReal.instInv : Inv ℝ≥0∞ := ⟨ENNReal.inv⟩

example : TrOv.ENNReal.instInv = ENNReal.instInv := rfl

open Lean Elab Meta in
/-- The structure `e` with the value of each field `field`, also in its parents, replaced by `f` of it. -/
partial def TrShut.replace (field : Name) (f : Expr → TermElabM Expr) (e : Expr) : TermElabM Expr := do
  let some (c, args) ← constructorApp? e | return e
  let fields := getStructureFields (← getEnv) c.induct
  mkAppN e.getAppFn <$> args.mapIdxM fun k a =>
    if k < c.numParams then pure a else if fields[k - c.numParams]! == field then f a else TrShut.replace field f a

open Lean Elab Command Meta in
/-- `shut I f N`: `N` is the value of the field `f` in the instance `I`, and `TrOv.I` is `I` with `N` in that place. -/
elab tk:"shut " inst:ident field:ident name:ident : command => liftTermElabM do
  let i ← getConstInfoDefn inst.getId
  let us := i.levelParams.map mkLevelParam
  let define (name : Name) (type value : Expr) (hints : ReducibilityHints) : TermElabM Unit := do
    addDecl <| .defnDecl { i with name, type, value, hints, all := [name] }
    addDeclarationRangesFromSyntax name tk
