-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Mathlib
import Batteries
open Lean Meta Elab Term Command
/-! For each structure with default values: S.ofDefaults, which fills them and runs the fields' tactics. What a tactic does not prove stays an argument. -/

/-- What Mathlib's instances write where Lean has no default, with the law that says so. -/
def usual : List (Name × Name) := [(`nsmul, `nsmul_succ), (`zsmul, `zsmul_succ'), (`nnqsmul, `nnqsmul_def), (`qsmul, `qsmul_def), (`nnqsmul_def, `nnqsmul_def), (`qsmul_def, `qsmul_def)]
def isUsual (env : Environment) (s f : Name) : Bool := usual.any fun (g, law) => f == g && (findField? env s law).isSome
def usualTerm (f : Name) : TermElabM Term := match f with
  | `nsmul => `(nsmulRec)
  | `zsmul => `(zsmulRec nsmulRec)
  | `nnqsmul | `qsmul => `(_)
  | _ => `(fun _ _ => rfl)
def hasDefault (env : Environment) (s f : Name) : Bool := (getEffectiveDefaultFnForField? env s f).isSome || isUsual env s f
def tacticOf (env : Environment) (top s f : Name) : Option Name :=
  [top, s, (findField? env top f).getD s].findSome? fun p => let k := p ++ f ++ `_autoParam; if env.contains k then some k else none
/-- A datum that a tactic supplies. -/
def supplied (env : Environment) (top s f : Name) : Bool :=
  (tacticOf env top s f).isSome && ((getProjFnForField? env s f).bind env.find?).any (!·.isTheorem)
partial def soft (env : Environment) (top s : Name) : Bool :=
  (getStructureFields env s).any fun f => match isSubobjectField? env s f with
    | some p => soft env top p
    | none => hasDefault env top f || supplied env top s f
/-- The fields that are given: a parent with no default goes in whole. -/
partial def given (env : Environment) (top s : Name) : Array (Name × Name) :=
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
    | some p => if soft env top p then given env top p else #[(s, f)]
    | none => if hasDefault env top f then #[] else #[(s, f)]

partial def defaulted (env : Environment) (top s : Name) : Array Name :=
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
    | some p => if soft env top p then defaulted env top p else #[]
    | none => if hasDefault env top f then #[f] else #[]

def instanceOf (ty : Expr) (known : Array (Name × Expr)) (holes : Array Name) (more : Array Name := #[]) : TermElabM Expr := do
  let c ← more.mapM fun f => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← usualTerm f))
  let a ← known.mapM fun (f, x) => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← exprToSyntax x))
  let b ← holes.mapM fun f => `(Parser.Term.structInstField| $(mkIdent f):ident := ?$(mkIdent f))
  let items := a ++ b ++ c
  let e ← withoutErrToSorry <| elabTermEnsuringType (← `({ $items:structInstField,* })) ty
  synthesizeSyntheticMVarsNoPostponing
  return e

/-- The first of the holes whose type names no hole. -/
def ready (fs : Array (Name × Name)) (ok : Name × Name → Bool) : TermElabM (Option ((Name × Name) × MVarId × Expr)) :=
  fs.findSomeM? fun x => do
    let some m := (← getMCtx).findUserName? x.2 | return none
    let t := (← instantiateMVars (← m.getType)).cleanupAnnotations.headBeta
    return if ok x && !t.hasExprMVar then some (x, m, t) else none

partial def make (s : Name) : TermElabM Unit := do
  let env ← getEnv
  let c ← getConstInfo s
  let ctor := getStructureCtor env s
  let tactic (x : Name × Name) := tacticOf env s x.1 x.2
  let kind (x : Name × Name) (t : Expr) : MetaM BinderInfo := return if (isSubobjectField? env x.1 x.2).isSome && (← isClass? t).isSome then .instImplicit else .default
  forallBoundedTelescope ctor.type ctor.numParams fun ps _ => do
    let ty := mkAppN (mkConst s (c.levelParams.map mkLevelParam)) ps
    let rec last (e : Expr) (fs : Array (Name × Name)) (xs : Array Expr) : TermElabM Unit := do
      if fs.isEmpty then
        let v ← instantiateMVars (← mkLambdaFVars (ps ++ xs) (← instantiateMVars e))
        let t ← instantiateMVars (← mkForallFVars (ps ++ xs) ty)
        if v.hasMVar || v.hasSorry then throwError "open"
        let n := s ++ `ofDefaults
        if ← isProp ty then
          addDecl <| .thmDecl { name := n, levelParams := c.levelParams, type := t, value := v }
        else
          let v ← withDeclNameForAuxNaming n <| abstractNestedProofs (cache := false) v
          addDecl <| .defnDecl { name := n, levelParams := c.levelParams, type := t, value := v, hints := .abbrev, safety := .safe }
          setReducibleAttribute n
      else
        let some (x, m, t) ← ready fs (fun _ => true) | throwError "no field is ready"
        let own := ((tactic x).bind fun k => (evalSyntaxConstant env {} k).toOption).toList
        let byRfl ← `(tactic| (intros; rfl))
        let law ← isProp t
        for tac in own ++ (if law then [byRfl.raw] else []) do
          if ← m.isAssigned then break
          let saved ← saveState
          tryCatchRuntimeEx (do
            let g ← mkFreshExprSyntheticOpaqueMVar t
            let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <| withCurrHeartbeats <| withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
            let p ← instantiateMVars g
            if !left.isEmpty || p.hasSorry || p.hasExprMVar then throwError "left"
            m.assign p) fun _ => saved.restore
        let rest := fs.filter (· != x)
        if ← m.isAssigned then last e rest xs else
        withLocalDecl x.2 (← kind x t) t fun y => do m.assign y; last e rest (xs.push y)
    -- first the fields whose types need no default
    let rec first (fs : Array (Name × Name)) (known : Array (Name × Expr)) : TermElabM Unit := do
      let saved ← saveState
      discard <| instanceOf ty known (fs.map (·.2) ++ defaulted env s s)
      let next ← ready fs fun x => (tactic x).isNone
      saved.restore
      match next with
