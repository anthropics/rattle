-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! `inferInstanceAs` unfolds each operation of the instance that it copies into `c._aux_n`. Here that operation, and each law, is a projection of the instance again. -/
open Lean Meta Elab Command
namespace TrMeta
def isAux (c : Name) : Name → Bool | .str p s => p == c && (s.startsWith "_aux_" || s.startsWith "_proof_") | _ => false
/-- The instance of the same class at what the types unfold to. -/
partial def source (ty : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let info ← getFunInfo ty.getAppFn
  let mut moved := false
  let mut args : Array (Option Expr) := #[]
  for a in ty.getAppArgs, p in info.paramInfo do
    if p.isInstImplicit then args := args.push none
    else if let some b ← (if !moved && (← isType a) then withTransparency .all (unfoldDefinition? a) else pure none) then
      moved := true; args := args.push (some b.headBeta)
    else args := args.push (some a)
  unless moved do return none
  let ty' ← try mkAppOptM ty.getAppFn.constName! args catch _ => return none
  if let some i ← synthInstance? ty' then return some i
  source ty' (fuel - 1)
partial def walk (c : Name) (e i : Expr) : MetaM (Array Declaration) := do
  let e := (← if ← isProof e then pure e else whnfI e).eta
  let .const k ls := e.getAppFn | return #[]
  if isAux c k then
    let ys := e.getAppArgs
    unless ys.all (·.isFVar) && ls.all (·.isParam) do return #[]
    let d ← getConstInfo k
    let v ← instantiateMVars (← mkLambdaFVars ys i)
    if v.hasFVar || v.hasMVar then return #[]
    let us := ls.map fun | .param u => u | _ => .anonymous
    let type := d.type.instantiateLevelParams d.levelParams ls
    if d.isTheorem then return #[.thmDecl { name := `TrOv ++ k, levelParams := us, type, value := v }]
    unless ← withTransparency .all (isDefEq v (d.value!.instantiateLevelParams d.levelParams ls)) do throwError "another instance"
    return #[.defnDecl { name := `TrOv ++ k, levelParams := us, type, value := v, hints := .abbrev, safety := .safe }]
  let some (.ctorInfo ci) := (← getEnv).find? k | return #[]
  let some s := getStructureInfo? (← getEnv) ci.induct | return #[]
  let mut out := #[]
  for f in s.fieldNames, a in e.getAppArgs[ci.numParams:] do
    if a.getUsedConstants.any (isAux c) then out := out ++ (← walk c a (← withTransparency .all (mkProjection i f)))
