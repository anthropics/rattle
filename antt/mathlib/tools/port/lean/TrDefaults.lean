











            add (d ++ `gcongr) (← mkForallFVars (xs ++ ys) (← Core.betaReduce q)) (← mkLambdaFVars (xs ++ ys) v)
            if !left.isEmpty || p.hasSorry || p.hasExprMVar then throwError "left"
            let g ← mkFreshExprSyntheticOpaqueMVar t
            let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <| withCurrHeartbeats <| withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
            let p ← instantiateMVars g
            m.assign p) fun _ => saved.restore
          addDecl <| .defnDecl { name := n, levelParams := c.levelParams, type := t, value := v, hints := .abbrev, safety := .safe }
          addDecl <| .thmDecl { name := n, levelParams := c.levelParams, type := t, value := v }
          if ← m.isAssigned then break
          let .forallE _ d _ _ ← whnfD (← inferType v) | throwError "no field"
          let h ← if let some (a, _) := e.iff? then mkAppM ``Iff.refl #[a] else pure (mkApp q (← mkFreshExprMVar β))
          let l := e
          let saved ← saveState
          let v := mkAppN (mkConst d (c.levelParams.map mkLevelParam)) (xs ++ ys)
          let v ← withDeclNameForAuxNaming n <| abstractNestedProofs (cache := false) v
          mkLambdaFVars zs (← instantiateMVars h))
          setReducibleAttribute n
          tryCatchRuntimeEx (do
          unless ← withTransparency .all (isDefEq (← inferType h) e) do throwError "no law {l}"
          v := mkApp v (← carry α β w u d (.proj k.induct j i) true)
          withNewBinderInfos ((ys.extract 0 2).map (·.fvarId!, .implicit)) do
        else
        for j in [0:k.numFields] do
        for tac in own ++ (if law then [byRfl.raw] else []) do
        forallBoundedTelescope (← unfoldDefinition r) (some 3) fun ys q => do
        if v.hasMVar || v.hasSorry then throwError "open"
        if ← isProp ty then
        if ← m.isAssigned then last e rest xs else
        let byRfl ← `(tactic| (intros; rfl))
        let i ← synthInstance (← mkAppOptM t.getAppFn.constName! (t.getAppArgs.map fun a => if a.isFVar || !a.containsFVar α.fvarId! then some (a.replaceFVar α β) else none))
        let k := getStructureCtor (← getEnv) t.getAppFn.constName!
        let law ← isProp t
        let mut v := mkAppN (mkConst k.name t.getAppFn.constLevels!) t.getAppArgs
        let n := s ++ `ofDefaults
        let own := ((tactic x).bind fun k => (evalSyntaxConstant env {} k).toOption).toList
        let rest := fs.filter (· != x)
        let some (x, m, t) ← ready fs (fun _ => true) | throwError "no field is ready"
        let t ← instantiateMVars (← mkForallFVars (ps ++ xs) ty)
        let v ← instantiateMVars (← mkLambdaFVars (ps ++ xs) (← instantiateMVars e))
        unless [``Monotone, ``StrictMono, ``Antitone, ``StrictAnti].any r.isAppOf do return
        unless isStructure (← getEnv) t.getAppFn.constName! do throwError "no structure"
        withLocalDecl x.2 (← kind x t) t fun y => do m.assign y; last e rest (xs.push y)
        ys := ys.push (← forallTelescope t fun zs e => do
        ys := ys.push v
      discard <| instanceOf ty known (fs.map (·.2) ++ defaulted env s s)
      else
      else if (← x.fvarId!.getBinderInfo).isInstImplicit && t.containsFVar α.fvarId! then
      else if t.isAppOf ``Function.Injective then ys := ys.push (← mkAppM ``Function.LeftInverse.injective #[← mkExpectedTypeHint p (← mkAppM ``Function.LeftInverse #[w, u])])
      else if ← isProp t then
      else keep := keep.push x; ys := ys.push x
      forallTelescope c.type fun xs r => do
      if fs.isEmpty then
      if s.startsWith "_gcongr_" then add (p ++ if s == "_gcongr_1" then `gcongr else `gcongr') c.type (c.value! (allowOpaque := true)) else
      if seen.contains d then continue
      if x == f then ys := ys.push u
      let .str p s := d | continue
      let add (n : Name) (type value : Expr) := addDecl <| .thmDecl { name := n, levelParams := c.levelParams, type, value }
      let c ← getConstInfo d
      let d := l.declName
      let next ← ready fs fun x => (tactic x).isNone
      let saved ← saveState
      let t := (← instantiateMVars (← inferType x)).replaceFVars (xs.extract 0 ys.size) ys
      match next with
      saved.restore
      seen := seen.insert d
      | none => last (← instanceOf ty known (fs.map (·.2)) ((defaulted env s s).filter (isUsual env s))) fs (known.map (·.2))
      | some (x, _, t) => withLocalDecl x.2 (← kind x t) t fun y => first (fs.filter (· != x)) (known.push (x.2, y))
    -- first the fields whose types need no default
    addDecl <| .defnDecl { name := n, levelParams := c.levelParams, type := ← mkForallFVars all (r.replaceFVars xs ys), value := v, hints := .abbrev, safety := .safe }
    first (given env s s) #[]
    for l in ls do
    for x in xs do
    let .defnInfo _ := c | continue
    let .forallE _ α β _ ← inferType f | throwError "no map"
    let .inductInfo _ := c | continue
    let all := types ++ #[w, u, p, q] ++ keep.filter (!types.contains ·)
    let m := env.header.moduleNames[m.toNat]!
    let mut keep := #[]
    let mut ys := #[]
    let n := s ++ `along
    let rec first (fs : Array (Name × Name)) (known : Array (Name × Expr)) : TermElabM Unit := do
    let rec last (e : Expr) (fs : Array (Name × Name)) (xs : Array Expr) : TermElabM Unit := do
    let some f ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == `f) | throwError "no f"
    let some m := (← getMCtx).findUserName? x.2 | return none
    let some m := env.getModuleIdxFor? s | continue
    let some s := r.getAppFn.constName? | throwError "no class"
    let t := (← instantiateMVars (← m.getType)).cleanupAnnotations.headBeta
    let ty := mkAppN (mkConst s (c.levelParams.map mkLevelParam)) ps
    let types ← keep.filterM fun x => return !(← x.fvarId!.getBinderInfo).isInstImplicit
    let uw ← withLocalDeclD `b β fun b => do mkForallFVars #[b] (← mkEq (mkApp u (mkApp w b)) b)
    let v ← withDeclNameForAuxNaming n <| abstractNestedProofs (cache := false) (← instantiateMVars (← mkLambdaFVars all (mkAppN (mkConst g (c.levelParams.map mkLevelParam)) ys)))
    let wu ← withLocalDeclD `a α fun a => do mkForallFVars #[a] (← mkEq (mkApp w (mkApp u a)) a)
    mkLambdaFVars #[x] (← carry α β w u b (mkApp e (← carry α β w u d x (!up))).headBeta up)
    return if ok x && !t.hasExprMVar then some (x, m, t) else none
    setReducibleAttribute n
    try liftTermElabM (along g); ok := ok + 1 catch ex => bad := bad.push (g, ← ex.toMessageData.toString)
    try liftTermElabM (make s); ok := ok + 1 catch ex => bad := bad.push (s, ← ex.toMessageData.toString)
    unless (m.getRoot == `Mathlib && !(`Mathlib.Tactic).isPrefixOf m && !(`Mathlib.Util).isPrefixOf m && !(`Mathlib.Lean).isPrefixOf m && !(`Mathlib.Testing).isPrefixOf m && !([`Mathlib, `Lean, `Tactic].contains s.getRoot)) || [`Monad, `Applicative, `Functor].contains s do continue
    unless g.getPrefix == `Function.Injective && (c.type.getForallBody.getAppFn.constName?.any (isClass env)) do continue
    unless isStructure env s && !s.isInternal && soft env s s do continue
    unless α.isFVar && β.isFVar do throwError "no types"
    withLocalDeclD `wrap (← mkArrow β α) fun w => do withLocalDeclD `unwrap (← mkArrow α β) fun u => do
    withLocalDeclD `wrap_unwrap wu fun p => withLocalDeclD `unwrap_wrap uw fun q => do
    | none => hasDefault env top f || supplied env top s f
    | none => if hasDefault env top f then #[] else #[(s, f)]
    | none => if hasDefault env top f then #[f] else #[]
    | some p => if soft env top p then defaulted env top p else #[]
    | some p => if soft env top p then given env top p else #[(s, f)]
    | some p => soft env top p
  (getStructureFields env s).any fun f => match isSubobjectField? env s f with
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
  (tacticOf env top s f).isSome && ((getProjFnForField? env s f).bind env.find?).any (!·.isTheorem)
  [top, s, (findField? env top f).getD s].findSome? fun p => let k := p ++ f ++ `_autoParam; if env.contains k then some k else none
  for (_, ls) in (Mathlib.Tactic.GCongr.gcongrExt.getState (← getEnv)).toList do
  for (g, c) in env.constants.map₁.toList do
  for (s, c) in env.constants.map₁.toList do
  forallBoundedTelescope ctor.type ctor.numParams fun ps _ => do
  forallTelescope c.type fun xs r => do
  fs.findSomeM? fun x => do
  if !t.containsFVar α.fvarId! then return e
  if b.hasLooseBVars then throwError "dependent"
  if t == α then return mkApp (if up then w else u) e
  let .forallE n d b bi := t | throwError "no arrow"
  let a ← known.mapM fun (f, x) => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← exprToSyntax x))
  let b ← holes.mapM fun f => `(Parser.Term.structInstField| $(mkIdent f):ident := ?$(mkIdent f))
  let c ← getConstInfo g
  let c ← getConstInfo s
  let c ← more.mapM fun f => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← usualTerm f))
  let ctor := getStructureCtor env s
  let e ← withoutErrToSorry <| elabTermEnsuringType (← `({ $items:structInstField,* })) ty
  let env ← getEnv
  let env ← getEnv
  let env ← getEnv
  let items := a ++ b ++ c
  let kind (x : Name × Name) (t : Expr) : MetaM BinderInfo := return if (isSubobjectField? env x.1 x.2).isSome && (← isClass? t).isSome then .instImplicit else .default
  let mut bad : Array (Name × String) := #[]
  let mut bad : Array (Name × String) := #[]
  let mut ok : Nat := 0
  let mut ok : Nat := 0
  let mut seen : NameSet := {}
  let tactic (x : Name × Name) := tacticOf env s x.1 x.2
  logInfo m!"along: made {ok}, not {bad.size}: {bad.map fun (s, w) => s!"{s.getString!}: {(w.replace "\n" " ").take 60}"}"
  logInfo m!"made {ok}, not {bad.size}: {bad.map fun (s, w) => s!"{s}: {w.take 90}"}"
  return e
  synthesizeSyntheticMVarsNoPostponing
  withLocalDecl n bi (if up then d else d.replaceFVar α β) fun x => do
  | _ => `(fun _ _ => rfl)
  | `nnqsmul | `qsmul => `(_)
  | `nsmul => `(nsmulRec)
  | `zsmul => `(zsmulRec nsmulRec)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! For each class S that Function.Injective.s pulls back: S.along, which carries S β to α along w : β → α and u : α → β. -/
/-! For each fact of gcongr that is stated as Monotone f or its kin, or as an iff: X.gcongr, from a ≤ b to f a ≤ f b. -/
/-! For each structure with default values: S.ofDefaults, which fills them and runs the fields' tactics. What a tactic does not prove stays an argument. -/
/-- A datum that a tactic supplies. -/
/-- e : t with β for α, as a term of t. -/
/-- The fields that are given: a parent with no default goes in whole. -/
/-- The first of the holes whose type names no hole. -/
/-- What Mathlib's instances write where Lean has no default, with the law that says so. -/
def along (g : Name) : TermElabM Unit := do
def hasDefault (env : Environment) (s f : Name) : Bool := (getEffectiveDefaultFnForField? env s f).isSome || isUsual env s f
def instanceOf (ty : Expr) (known : Array (Name × Expr)) (holes : Array Name) (more : Array Name := #[]) : TermElabM Expr := do
def isUsual (env : Environment) (s f : Name) : Bool := usual.any fun (g, law) => f == g && (findField? env s law).isSome
def ready (fs : Array (Name × Name)) (ok : Name × Name → Bool) : TermElabM (Option ((Name × Name) × MVarId × Expr)) :=
def supplied (env : Environment) (top s f : Name) : Bool :=
def tacticOf (env : Environment) (top s f : Name) : Option Name :=
def usual : List (Name × Name) := [(`nsmul, `nsmul_succ), (`zsmul, `zsmul_succ'), (`nnqsmul, `nnqsmul_def), (`qsmul, `qsmul_def), (`nnqsmul_def, `nnqsmul_def), (`qsmul_def, `qsmul_def)]
def usualTerm (f : Name) : TermElabM Term := match f with
import Batteries
import Mathlib
open Lean Meta Elab Term Command
partial def carry (α β w u : Expr) (t e : Expr) (up : Bool) : MetaM Expr := do
partial def defaulted (env : Environment) (top s : Name) : Array Name :=
partial def given (env : Environment) (top s : Name) : Array (Name × Name) :=
partial def make (s : Name) : TermElabM Unit := do
partial def soft (env : Environment) (top s : Name) : Bool :=
run_cmd do
run_cmd do
run_cmd liftTermElabM do
