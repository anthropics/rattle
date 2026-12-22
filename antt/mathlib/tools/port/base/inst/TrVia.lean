










                if let .some v ← (try trySynthInstance t catch _ => pure .none) then discard <| isDefEq x v
              if (← x.mvarId!.isAssigned) then continue
              if b.isInstImplicit || (← isClass? t).isSome then
              if let .some v ← (try trySynthInstance t catch _ => pure .none) then discard <| isDefEq x v
              let t ← instantiateMVars (← inferType x)
            for (x, b) in xs.zip bs do
            if (← x.mvarId!.isAssigned) then continue
            if b.isInstImplicit || (← isClass? t).isSome then
            let t ← instantiateMVars (← inferType x)
          best.modify fun b => if (b.find? n).all (last < ·.1) then b.insert n (last, { name := n, levelParams := cj.levelParams, type := t, value := v }) else b
          for (x, b) in xs.zip bs do
          for _ in [0:3] do
          if (← getEnv).contains n then return
          if let some v ← (try synthInstance? t catch _ => pure none) then return .done v
          if v.hasMVar || t.hasMVar then return
          let (t, v) := (← mkForallFVars ys t, ← mkLambdaFVars ys v)
          let (v, t) := (← instantiateMVars (mkAppN ci xs), ← instantiateMVars res)
          let (xs, bs, res) ← forallMetaTelescope (← inferType ci)
          let ci ← mkConstWithFreshMVarLevels i
          let cls := t.getAppFn.constName!
          let f := r.getAppArgs[0]!
          let last := (t.getUsedConstants ++ v.getUsedConstants).foldl (fun m c => max m (((env.getModuleIdxFor? c).map (·.toNat)).getD 0)) 0
          let n := f.getAppFn.constName! ++ Name.mkSimple ("inst" ++ cls.getString!)
          let some w ← synthInstance? t | return
          let t ← Meta.transform (← inferType e) (pre := fun e => return if e.isAppOfArity ``TangentSpace 12 then .done e.getAppArgs[2]! else .continue)
          unless roads.contains w.getAppFn.constName! do return
          unless ← isDefEq res.getAppArgs[0]! f do return
        addDecl (.thmDecl { name := n, levelParams := cj.levelParams, type := ← mkForallFVars ys t, value := ← mkLambdaFVars ys v })
        for _ in [0:2] do
        forallTelescope cj.type fun ys r => do
        if (← getEnv).contains n then return
        if e.isApp && e.getAppFn.isConst && !e.hasLooseBVars && (← isClass? (← inferType e)).isSome && (← inferType e).getAppArgs.any (·.isAppOf ``TangentSpace) then
        if e.isAppOfArity ``TangentSpace 12 then return .done e.getAppArgs[2]!
        if f == ``Subtype || f == ``UniformSpace.Completion || f == ``AbstractCompletion.space then return
        if t.hasMVar then return
        IO.println s!"+{n}"
        let (xs, bs, res) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels i))
        let n := f ++ Name.mkSimple ("inst" ++ t.getAppFn.constName!.getString! ++ "OfValued")
        let some f := r.getAppArgs[0]!.getAppFn.constName? | return
        let some v ← synthInstance? t | return
        let t ← instantiateMVars res
        return .continue)
        unless ← isDefEq res.getAppArgs[0]! r.getAppArgs[0]! do return
      addDecl (.defnDecl { name := n, levelParams := cj.levelParams, type := t, value := v, hints := .abbrev, safety := .safe })
      addDecl (if ← isProp t then .thmDecl { name := n, levelParams := cj.levelParams, type := t, value := v } else .defnDecl { name := n, levelParams := cj.levelParams, type := t, value := v, hints := .abbrev, safety := .safe })
      forallTelescope cj.type fun ys r => do
      if (← getEnv).contains n || f == ``Subtype then return
      IO.println s!"+{n}"
      IO.println s!"~{n}"
      let (t, v) := (← mkForallFVars ys (← inferType v), ← mkLambdaFVars ys v)
      let (t, v) := (← mkForallFVars ys r, ← mkLambdaFVars ys v)
      let n := f ++ `instUniformSpaceOfValued
      let n := j ++ `plain
      let r' ← Meta.transform r (pre := fun e => do
      let some f := r.getAppArgs[0]!.getAppFn.constName? | return
      let some v ← (try synthInstance? r' catch _ => pure none) | return
      let v ← mkAppOptM ``Valued.toUniformSpace (r.getAppArgs.map some ++ #[some (mkAppN (mkConst j (cj.levelParams.map .param)) ys)])
      setReducibilityStatus n .reducible
      tryCatchRuntimeEx (handler := fun _ => pure ()) <| withCurrHeartbeats <| withOptions (·.set `maxHeartbeats (40000 : Nat)) <| withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) <|
      unless ← isDefEq v (mkAppN (mkConst j (cj.levelParams.map .param)) ys) do return
    addDecl (.thmDecl d)
    for i in [``Valued.toIsUniformAddGroup, ``Valued.instIsTopologicalRing, ``Valued.isTopologicalDivisionRing, ``Valued.completable] do
    for i in roads do
    forallTelescope cj.type fun ys r => do
    forallTelescope cj.type fun ys r => do
    if (t.isAppOf ``FunLike || t.isAppOf ``EquivLike) && heads.contains (t.getAppArgs[0]!.getAppFn.constName?.getD .anonymous) then maps := maps.push c
    IO.println s!"{n}"
    let cj ← getConstInfo j
    let cj ← getConstInfo j
    let cj ← getConstInfo j
    let cj ← getConstInfo j
    let t := (← getConstInfo c).type.getForallBody
    unless cj.type.getForallBody.getAppArgs.any (·.isAppOf ``TangentSpace) do continue
    unless cj.type.getForallBody.isAppOf ``Valued do continue
    unless cj.type.getForallBody.isAppOf ``Valued do continue
  ``ContIntertwiningMap, ``ContinuousAlgEquiv, ``ContinuousAlgHom, ``ContinuousLinearEquiv, ``ContinuousLinearMap, ``ContinuousLinearMapWOT, ``LinearEquiv,
  ``ContinuousAlgEquivClass.toHomeomorphClass]
  ``ContinuousSemilinearMapClass.toContinuousMapClass, ``DistribMulActionSemiHomClass.toAddMonoidHomClass, ``MulSemiringActionSemiHomClass.toRingHomClass,
  ``DistribMulActionHom, ``GradedAlgHom, ``LeftInvariantDerivation, ``LieDerivation, ``LieEquiv, ``LieHom, ``LieModuleEquiv, ``LieModuleHom, ``LinearIsometry,
  ``LinearIsometryEquiv, ``LinearMap, ``MulAlgebraNorm, ``MulSemiringActionHom, ``NonUnitalAlgHom, ``NonUnitalStarAlgHom, ``Polynomial.Gal, ``PositiveContinuousLinearMap,
  ``MulSemiringActionSemiHomClass.toMonoidHomClass, ``NonUnitalAlgEquivClass.toRingEquivClass, ``NonUnitalAlgHomClass.toNonUnitalRingHomClass, ``NonUnitalAlgSemiHomClass.toMulHomClass,
  ``PositiveLinearMap, ``Seminorm, ``StarAlgEquiv, ``StarAlgHom, ``UniformConvergenceCLM, ``ContRepresentation.Equiv, ``QuadraticMap.Isometry, ``QuadraticMap.IsometryEquiv,
  ``Representation.Equiv, ``Representation.IntertwiningMap, ``LinearMap.BilinForm.Isometry, ``LinearMap.BilinForm.IsometryEquiv]
  ``SemilinearEquivClass.instSemilinearMapClass, ``SemilinearEquivClass.toAddEquivClass,
  ``SemilinearIsometryClass.toIsometryClass, ``SemilinearIsometryEquivClass.toSemilinearIsometryClass, ``SemilinearMapClass.instAddMonoidHomClass,
  ``SemilinearMapClass.toAddHomClass, ``SeminormClass.toAddGroupSeminormClass, ``AlgebraNormClass.toRingNormClass, ``MulAlgebraNormClass.toMulRingNormClass,
  for (c, _) in (instanceExtension.getState env).instanceNames.toList do
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
  for (n, _, d) in (← best.get).toList do
  for j in maps.qsort Name.lt do
  let best ← IO.mkRef ({} : NameMap (Nat × TheoremVal))
  let env ← getEnv
  let env ← getEnv
  let env ← getEnv
  let env ← getEnv
  let mut maps : Array Name := #[]
#eval IO.println "+AddLeftMono.toAddLeftReflectLT\n+AddGroup.toAddLeftReflectLE\n+AddGroup.toAddLeftReflectLT\n+AddRightMono.toAddRightReflectLT\n+AddGroup.toAddRightReflectLE\n+AddGroup.toAddRightReflectLT\n+AddLeftMono.toAddRightMono\n+AddLeftStrictMono.toAddRightStrictMono\n+AddLeftReflectLE.toAddRightReflectLE\n+AddLeftReflectLT.toAddRightReflectLT\n+AddRightMono.toAddRightStrictMono\n+MulLeftMono.toMulLeftReflectLT\n+Group.toMulLeftReflectLE\n+Group.toMulLeftReflectLT\n+MulRightMono.toMulRightReflectLT\n+Group.toMulRightReflectLE\n+Group.toMulRightReflectLT\n+MulLeftMono.toMulRightMono\n+MulLeftStrictMono.toMulRightStrictMono\n+MulLeftReflectLE.toMulRightReflectLE\n+MulLeftReflectLT.toMulRightReflectLT\n+MulRightMono.toMulRightStrictMono"
#eval IO.println "+Nat.instZeroOfOfNat\n+Nat.instOneOfOfNat\n+Int.instZeroOfOfNat\n+Int.instOneOfOfNat\n+Rat.instZeroOfOfNat\n+Rat.instOneOfOfNat\n+Fin.instZeroOfOfNat\n+Fin.instOneOfOfNat"
#eval IO.println "+Real.instInnerProductSpaceReal"
#eval IO.println "Complex.instNormedSpaceReal\nComplex.instMeasureSpace\nEuclideanSpace.instMeasureSpace"
-- 0 and 1 of the numbers, where no algebra is at hand yet.
-- Behind a ~, no slot: an instance at a synonym that stays open is the instance at what it stands for.
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
-- The inner product by which Lean's statements make ℝ a normed space over itself.
-- The laws of a valued ring at each named type.
-- The roads between the monotonicity classes, at the classes' own names.
-- The uniformity of a valued ring at each named type.
/-! Shortcuts: an instance whose result does not tell all its arguments (an out-parameter), taken at each named type of maps; and instances at closed types.
/-- The types of maps at which a road was found. -/
@[reducible] def Fin.instOneOfOfNat {n : ℕ} [NeZero n] : One (Fin n) := One.ofOfNat1
@[reducible] def Fin.instZeroOfOfNat {n : ℕ} [NeZero n] : Zero (Fin n) := Zero.ofOfNat0
@[reducible] def Int.instOneOfOfNat : One ℤ := One.ofOfNat1
@[reducible] def Int.instZeroOfOfNat : Zero ℤ := Zero.ofOfNat0
@[reducible] def Nat.instOneOfOfNat : One ℕ := One.ofOfNat1
@[reducible] def Nat.instZeroOfOfNat : Zero ℕ := Zero.ofOfNat0
@[reducible] def Rat.instOneOfOfNat : One ℚ := One.ofOfNat1
@[reducible] def Rat.instZeroOfOfNat : Zero ℚ := Zero.ofOfNat0
@[reducible] noncomputable def Complex.instMeasureSpace : MeasureTheory.MeasureSpace ℂ := measureSpaceOfInnerProductSpace
@[reducible] noncomputable def Complex.instNormedSpaceReal : NormedSpace ℝ ℂ := NormedSpace.complexToReal
@[reducible] noncomputable def EuclideanSpace.instMeasureSpace {ι : Type*} [Fintype ι] : MeasureTheory.MeasureSpace (EuclideanSpace ℝ ι) := measureSpaceOfInnerProductSpace
@[reducible] noncomputable def Real.instInnerProductSpaceReal : InnerProductSpace ℝ ℝ := RCLike.toInnerProductSpaceReal
def heads : List Name := [``WeakDual, ``AbstractMeasure, ``AlgEquiv, ``AlgHom, ``AlgebraNorm, ``BialgEquiv, ``BialgHom, ``CharacterModule, ``CoalgEquiv, ``CoalgHom, ``CompletelyPositiveMap,
def roads : List Name := [``AlgEquivClass.toRingEquivClass, ``AlgHomClass.toRingHomClass, ``ContinuousSemilinearEquivClass.continuousSemilinearMapClass,
import Mathlib
open Lean Meta Elab Command
run_meta do
run_meta do
run_meta do
run_meta do
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 4000 in
src/inst.rs reads TrVia.dump (tables.sh) and TrVia.tsv, the names that this file prints. -/
theorem AddGroup.toAddLeftReflectLE {α : Type*} [AddGroup α] [LE α] [AddLeftMono α] : AddLeftReflectLE α := inferInstance
theorem AddGroup.toAddLeftReflectLT {α : Type*} [AddGroup α] [LT α] [AddLeftStrictMono α] : AddLeftReflectLT α := inferInstance
theorem AddGroup.toAddRightReflectLE {α : Type*} [AddGroup α] [LE α] [AddRightMono α] : AddRightReflectLE α := inferInstance
theorem AddGroup.toAddRightReflectLT {α : Type*} [AddGroup α] [LT α] [AddRightStrictMono α] : AddRightReflectLT α := inferInstance
theorem AddLeftMono.toAddLeftReflectLT {α : Type*} [Add α] [LinearOrder α] [AddLeftMono α] : AddLeftReflectLT α := inferInstance
theorem AddLeftMono.toAddRightMono {α : Type*} [AddCommSemigroup α] [LE α] [AddLeftMono α] : AddRightMono α := inferInstance
theorem AddLeftReflectLE.toAddRightReflectLE {α : Type*} [AddCommSemigroup α] [LE α] [AddLeftReflectLE α] : AddRightReflectLE α := inferInstance
theorem AddLeftReflectLT.toAddRightReflectLT {α : Type*} [AddCommSemigroup α] [LT α] [AddLeftReflectLT α] : AddRightReflectLT α := inferInstance
theorem AddLeftStrictMono.toAddRightStrictMono {α : Type*} [AddCommSemigroup α] [LT α] [AddLeftStrictMono α] : AddRightStrictMono α := inferInstance
theorem AddRightMono.toAddRightReflectLT {α : Type*} [Add α] [LinearOrder α] [AddRightMono α] : AddRightReflectLT α := inferInstance
theorem AddRightMono.toAddRightStrictMono {α : Type*} [Add α] [IsRightCancelAdd α] [PartialOrder α] [AddRightMono α] : AddRightStrictMono α := inferInstance
theorem Group.toMulLeftReflectLE {α : Type*} [Group α] [LE α] [MulLeftMono α] : MulLeftReflectLE α := inferInstance
theorem Group.toMulLeftReflectLT {α : Type*} [Group α] [LT α] [MulLeftStrictMono α] : MulLeftReflectLT α := inferInstance
theorem Group.toMulRightReflectLE {α : Type*} [Group α] [LE α] [MulRightMono α] : MulRightReflectLE α := inferInstance
theorem Group.toMulRightReflectLT {α : Type*} [Group α] [LT α] [MulRightStrictMono α] : MulRightReflectLT α := inferInstance
theorem MulLeftMono.toMulLeftReflectLT {α : Type*} [Mul α] [LinearOrder α] [MulLeftMono α] : MulLeftReflectLT α := inferInstance
theorem MulLeftMono.toMulRightMono {α : Type*} [CommSemigroup α] [LE α] [MulLeftMono α] : MulRightMono α := inferInstance
theorem MulLeftReflectLE.toMulRightReflectLE {α : Type*} [CommSemigroup α] [LE α] [MulLeftReflectLE α] : MulRightReflectLE α := inferInstance
theorem MulLeftReflectLT.toMulRightReflectLT {α : Type*} [CommSemigroup α] [LT α] [MulLeftReflectLT α] : MulRightReflectLT α := inferInstance
theorem MulLeftStrictMono.toMulRightStrictMono {α : Type*} [CommSemigroup α] [LT α] [MulLeftStrictMono α] : MulRightStrictMono α := inferInstance
theorem MulRightMono.toMulRightReflectLT {α : Type*} [Mul α] [LinearOrder α] [MulRightMono α] : MulRightReflectLT α := inferInstance
theorem MulRightMono.toMulRightStrictMono {α : Type*} [Mul α] [IsRightCancelMul α] [PartialOrder α] [MulRightMono α] : MulRightStrictMono α := inferInstance
