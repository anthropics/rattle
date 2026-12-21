
          if ← withTransparency .all (isDefEq u ty) then found.set (some t)
        if u.isAppOf ty.getAppFn.constName! && !t.getUsedConstants.any (c.isPrefixOf ·) && !(← isProjectionFn t.getAppFn.constName!) then
        let u ← inferType t
        tryCatchRuntimeEx (do withCurrHeartbeats (addDecl x); addDeclarationRanges x.getTopLevelNames.head! ⟨r, r⟩) fun _ => pure ()
      for x in ← tryCatchRuntimeEx (one c d) (fun _ => pure #[]) do
      if (← found.get).isNone && !t.hasLooseBVars && t.getAppFn.isConst && (← getConstInfo t.getAppFn.constName!).type.getForallBody.isAppOf ty.getAppFn.constName! then
      if mk > m || (mk == m && (← line k) ≥ (← line c)) then return #[]
      if s.startsWith "_aux_" && !isPrivateName n && env.contains p then parents := parents.insert p
      let mk := ((env.getModuleIdxFor? k).map (·.toNat)).getD (m + 1)
      moved := true; args := args.push (some b.headBeta)
    ((w.instantiateLevelParams d.levelParams e.getAppFn.constLevels!).beta e.getAppArgs).forEach fun t => do
    else args := args.push (some a)
    else if let some b ← (if !moved && (← isType a) then withTransparency .all (unfoldDefinition? a) else pure none) then
    for k in i.getUsedConstants do
    if a.getUsedConstants.any (isAux c) then out := out ++ (← walk c a (← withTransparency .all (mkProjection i f)))
    if d.isTheorem then return #[.thmDecl { name := `TrOv ++ k, levelParams := us, type, value := v }]
    if let .const (.str p s) _ := e.getAppFn then if p == c && s.startsWith "_proof_" && !e.hasLooseBVars then calls.modify (·.push e)
    if let .str p s := n then
    if let some (.defnInfo d) := env.find? c then
    if p.isInstImplicit then args := args.push none
    if v.hasFVar || v.hasMVar then return #[]
    let d ← getConstInfo e.getAppFn.constName!
    let d ← getConstInfo k
    let env ← getEnv
    let m := (env.getModuleIdxFor? c).get!.toNat
    let some i ← (do if let some i ← source ty 4 then pure (some i) else named c ty v) | return #[]
    let some w := d.value? (allowOpaque := true) | continue
    let ty ← instantiateForall d.type xs
    let type := d.type.instantiateLevelParams d.levelParams ls
    let us := ls.map fun | .param u => u | _ => .anonymous
    let v ← instantiateMVars (← mkLambdaFVars ys i)
    let ys := e.getAppArgs
    return #[.defnDecl { name := `TrOv ++ k, levelParams := us, type, value := v, hints := .abbrev, safety := .safe }]
    unless ys.all (·.isFVar) && ls.all (·.isParam) do return #[]
    unless ← withTransparency .all (isDefEq v (d.value!.instantiateLevelParams d.levelParams ls)) do throwError "another instance"
    walk c v i
  for (n, _) in env.constants.map₁ do
  for a in ty.getAppArgs, p in info.paramInfo do
  for c in parents do
  for e in (← calls.get)[:6] do
  for f in s.fieldNames, a in e.getAppArgs[ci.numParams:] do
  found.get
  if fuel == 0 then return none
  if isAux c k then
  if let some i ← synthInstance? ty' then return some i
  let .const k ls := e.getAppFn | return #[]
  let calls ← IO.mkRef #[]
  let e := (← if ← isProof e then pure e else whnfI e).eta
  let env ← getEnv
  let found ← IO.mkRef none
  let info ← getFunInfo ty.getAppFn
  let mut args : Array (Option Expr) := #[]
  let mut moved := false
  let mut out := #[]
  let mut parents : NameSet := {}
  let r : DeclarationRange := ⟨⟨1, 0⟩, 0, ⟨1, 0⟩, 0⟩
  let some (.ctorInfo ci) := (← getEnv).find? k | return #[]
  let some s := getStructureInfo? (← getEnv) ci.induct | return #[]
  let ty' ← try mkAppOptM ty.getAppFn.constName! args catch _ => return none
  return out
  source ty' (fuel - 1)
  unless moved do return none
  v.forEach fun e => do
  withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats <| lambdaTelescope d.value fun xs v => do
-- Copyright 2026 Anthropic PBC
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
-- SPDX-License-Identifier: Apache-2.0
/-! `inferInstanceAs` unfolds each operation of the instance that it copies into `c._aux_n`. Here that operation, and each law, is a projection of the instance again. -/
/-- The instance of the same class at what the types unfold to. -/
/-- The same, as the proofs of the copy name it. -/
def all : MetaM Unit := do
def isAux (c : Name) : Name → Bool | .str p s => p == c && (s.startsWith "_aux_" || s.startsWith "_proof_") | _ => false
def line (k : Name) : MetaM Nat := return ((← findDeclarationRanges? k).map (·.range.pos.line)).getD 0
def named (c : Name) (ty v : Expr) : MetaM (Option Expr) := do
def one (c : Name) (d : DefinitionVal) : MetaM (Array Declaration) :=
end TrMeta
import Mathlib
namespace TrMeta
open Lean Meta Elab Command
partial def source (ty : Expr) (fuel : Nat) : MetaM (Option Expr) := do
partial def walk (c : Name) (e i : Expr) : MetaM (Array Declaration) := do
run_cmd liftTermElabM TrMeta.all
set_option Elab.async false in
set_option maxHeartbeats 0 in
