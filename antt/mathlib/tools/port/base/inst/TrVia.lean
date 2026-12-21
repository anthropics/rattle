-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! Shortcuts: an instance whose result does not tell all its arguments (an out-parameter), taken at each named type of maps; and instances at closed types.
src/inst.rs reads TrVia.dump (tables.sh) and TrVia.tsv, the names that this file prints. -/
open Lean Meta Elab Command

def roads : List Name := [``AlgEquivClass.toRingEquivClass, ``AlgHomClass.toRingHomClass, ``ContinuousSemilinearEquivClass.continuousSemilinearMapClass,
  ``ContinuousSemilinearMapClass.toContinuousMapClass, ``DistribMulActionSemiHomClass.toAddMonoidHomClass, ``MulSemiringActionSemiHomClass.toRingHomClass,
  ``MulSemiringActionSemiHomClass.toMonoidHomClass, ``NonUnitalAlgEquivClass.toRingEquivClass, ``NonUnitalAlgHomClass.toNonUnitalRingHomClass, ``NonUnitalAlgSemiHomClass.toMulHomClass,
  ``SemilinearEquivClass.instSemilinearMapClass, ``SemilinearEquivClass.toAddEquivClass,
  ``SemilinearIsometryClass.toIsometryClass, ``SemilinearIsometryEquivClass.toSemilinearIsometryClass, ``SemilinearMapClass.instAddMonoidHomClass,
  ``SemilinearMapClass.toAddHomClass, ``SeminormClass.toAddGroupSeminormClass, ``AlgebraNormClass.toRingNormClass, ``MulAlgebraNormClass.toMulRingNormClass,
  ``ContinuousAlgEquivClass.toHomeomorphClass]

/-- The types of maps at which a road was found. -/
def heads : List Name := [``WeakDual, ``AbstractMeasure, ``AlgEquiv, ``AlgHom, ``AlgebraNorm, ``BialgEquiv, ``BialgHom, ``CharacterModule, ``CoalgEquiv, ``CoalgHom, ``CompletelyPositiveMap,
  ``ContIntertwiningMap, ``ContinuousAlgEquiv, ``ContinuousAlgHom, ``ContinuousLinearEquiv, ``ContinuousLinearMap, ``ContinuousLinearMapWOT, ``LinearEquiv,
  ``DistribMulActionHom, ``GradedAlgHom, ``LeftInvariantDerivation, ``LieDerivation, ``LieEquiv, ``LieHom, ``LieModuleEquiv, ``LieModuleHom, ``LinearIsometry,
  ``LinearIsometryEquiv, ``LinearMap, ``MulAlgebraNorm, ``MulSemiringActionHom, ``NonUnitalAlgHom, ``NonUnitalStarAlgHom, ``Polynomial.Gal, ``PositiveContinuousLinearMap,
  ``PositiveLinearMap, ``Seminorm, ``StarAlgEquiv, ``StarAlgHom, ``UniformConvergenceCLM, ``ContRepresentation.Equiv, ``QuadraticMap.Isometry, ``QuadraticMap.IsometryEquiv,
  ``Representation.Equiv, ``Representation.IntertwiningMap, ``LinearMap.BilinForm.Isometry, ``LinearMap.BilinForm.IsometryEquiv]

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 4000 in
run_meta do
  let env ← getEnv
  let mut maps : Array Name := #[]
  for (c, _) in (instanceExtension.getState env).instanceNames.toList do
    let t := (← getConstInfo c).type.getForallBody
    if (t.isAppOf ``FunLike || t.isAppOf ``EquivLike) && heads.contains (t.getAppArgs[0]!.getAppFn.constName?.getD .anonymous) then maps := maps.push c
  let best ← IO.mkRef ({} : NameMap (Nat × TheoremVal))
  for j in maps.qsort Name.lt do
    let cj ← getConstInfo j
    for i in roads do
      tryCatchRuntimeEx (handler := fun _ => pure ()) <| withCurrHeartbeats <| withOptions (·.set `maxHeartbeats (40000 : Nat)) <| withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) <|
        forallTelescope cj.type fun ys r => do
          let f := r.getAppArgs[0]!
          let ci ← mkConstWithFreshMVarLevels i
          let (xs, bs, res) ← forallMetaTelescope (← inferType ci)
          unless ← isDefEq res.getAppArgs[0]! f do return
          for _ in [0:3] do
            for (x, b) in xs.zip bs do
              if (← x.mvarId!.isAssigned) then continue
              let t ← instantiateMVars (← inferType x)
              if b.isInstImplicit || (← isClass? t).isSome then
                if let .some v ← (try trySynthInstance t catch _ => pure .none) then discard <| isDefEq x v
          let (v, t) := (← instantiateMVars (mkAppN ci xs), ← instantiateMVars res)
          if v.hasMVar || t.hasMVar then return
          let cls := t.getAppFn.constName!
          let some w ← synthInstance? t | return
          unless roads.contains w.getAppFn.constName! do return
          let n := f.getAppFn.constName! ++ Name.mkSimple ("inst" ++ cls.getString!)
          if (← getEnv).contains n then return
          let (t, v) := (← mkForallFVars ys t, ← mkLambdaFVars ys v)
          let last := (t.getUsedConstants ++ v.getUsedConstants).foldl (fun m c => max m (((env.getModuleIdxFor? c).map (·.toNat)).getD 0)) 0
          best.modify fun b => if (b.find? n).all (last < ·.1) then b.insert n (last, { name := n, levelParams := cj.levelParams, type := t, value := v }) else b
  for (n, _, d) in (← best.get).toList do
    addDecl (.thmDecl d)
    IO.println s!"{n}"

@[reducible] noncomputable def Complex.instNormedSpaceReal : NormedSpace ℝ ℂ := NormedSpace.complexToReal
@[reducible] noncomputable def Complex.instMeasureSpace : MeasureTheory.MeasureSpace ℂ := measureSpaceOfInnerProductSpace
@[reducible] noncomputable def EuclideanSpace.instMeasureSpace {ι : Type*} [Fintype ι] : MeasureTheory.MeasureSpace (EuclideanSpace ℝ ι) := measureSpaceOfInnerProductSpace
#eval IO.println "Complex.instNormedSpaceReal\nComplex.instMeasureSpace\nEuclideanSpace.instMeasureSpace"

-- The uniformity of a valued ring at each named type.
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
    let cj ← getConstInfo j
    unless cj.type.getForallBody.isAppOf ``Valued do continue
    forallTelescope cj.type fun ys r => do
      let some f := r.getAppArgs[0]!.getAppFn.constName? | return
      let n := f ++ `instUniformSpaceOfValued
      if (← getEnv).contains n || f == ``Subtype then return
      let v ← mkAppOptM ``Valued.toUniformSpace (r.getAppArgs.map some ++ #[some (mkAppN (mkConst j (cj.levelParams.map .param)) ys)])
      let (t, v) := (← mkForallFVars ys (← inferType v), ← mkLambdaFVars ys v)
      addDecl (.defnDecl { name := n, levelParams := cj.levelParams, type := t, value := v, hints := .abbrev, safety := .safe })
      setReducibilityStatus n .reducible
      IO.println s!"+{n}"

-- The roads between the monotonicity classes, at the classes' own names.
