















































          #[none, none, ← mkLambdaFVars #[a] i, ← mkLambdaFVars #[a] forms, a, b, h])
          (mkApp2 (mkConst ``Good) (i.replaceFVar a b) (forms.replaceFVar a b))
          discard (isDefEq (← puts.getType) (← inferType h))
          let puts :: rest ← use g n | unreachable!
          puts.assign h
          solveAll rest
        ["mayReject"] else if x.isAppOf ``DecodeM.reservedIf && x.appArg!.isConstOf ``true then
        ["reserved"] else ["step", "bind", "skip"]
        add name type (← mkSorry type true)
        deeper (if first ≤ code then 50 else 0) (solve h.mvarId!)
        deeper 100 <| firstOf <| [``Good.entry, ``Good.twin].map fun n => do
        do solveAll (← split g (collectFVars {} test).fvarIds[0]!)]
        else if j != ``Gets then ["bind", "skip"] else if x.isAppOf ``DecodeM.mayReject then
        first ≤ code + 1 && code < first + count
        g.assign (← mkAppOptM ``Good.onlyIfEq
        guard (a.isFVar && !(← getLCtx).any (·.type.containsFVar a.fvarId!))
        if ← holds test then good g i forms else g.assign (mkApp (mkConst ``Good.nil) i)
        lemmas := lemmas.alter key fun a => some ((a.getD #[]).push n)
        let (``BEq.beq, #[_, _, a, b]) := test.getAppFnArgs | failure
        let g ← goal (mkApp2 (mkConst ``entry) rows o)
        let h ← mkFreshExprSyntheticOpaqueMVar
        let h ← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``Puts) instr slots reader i o)
        let instr := mkConst ``Instr
        let key := if p.getString! == "Row" then (p.getPrefix, "") else (p, (s.splitOn "_").head!)
        let slots ← mkFreshExprMVar (mkConst ``Slots)
        logError e.toMessageData
        logError m!"{name}: {e.toMessageData}"
        mkForallFVars xs (goodFor (mkApp (mkConst c) (mkAppN (mkConst k) xs)))
        return
        return ← solveAll (← use (← goal (mkApp2 (mkConst ``onlyIf) test forms)) ``Good.onlyIfAnd)
        setEnv before
        solve h.mvarId!,
        unless (← read).careful do throw e
        x.assign (← mkSorry (mkApp p l) true)
      "opcode {(String.ofList (Nat.toDigits 16 opcode)).toUpper}: {what}.\nLast step: {why}"
      (mkApp4 (mkConst ``Line.mk) (mkNatLit first) (mkNatLit count) variants read))
      (type.getArg! 0).isConstOf ``Instr)
      args := args.set! k (mkApp (mkConst ``join) (← mkListLit (mkConst ``Operands) (unmerged args[k]!)))
      args := args.set! k part
      do done (← use g ``Done.right).head! b waiting]
      explain what code <| firstOf <| tried.map fun (first, _, _, reader) => do
      firstOf [do
      for g in ← split g x, (lemma, _) in cases do g.withContext (discard (use g lemma))
      g := rest
      if !test.hasFVar then
      if (c.isTheorem || c.isAxiom) && (`X86.Encode).isPrefixOf p && !n.isInternalDetail then
      if field then return .done (← whnfR x) else return .continue)
      if index.hasFVar && !index.isFVar then return ← split g (collectFVars {} index).fvarIds[0]!
      if let some e ← unfoldDefinition? e then return ← view e
      if let some x ← waitsOn (e.getArg! r.getMajorIdx) then return x
      if test.isAppOf ``and then
      let #[α, slots, m, o] := first.getAppArgs | unreachable!
      let (what, tried) := ("no decoder line reads this form back", meant.toList ++ near.toList)
      let (x, g) ← g.intro1
      let [x, rest] ← use g ``Every.cons | unreachable!
      let field := (← getProjectionFnInfo? x.getAppFn.constName).any (!·.fromClass)
      let first ← instantiateMVars (← inferType (proof.getRevArg! 3))
      let meant ← near.findM? fun (_, _, vs, _) => same vs variants
      let near := (← read).lines.filter fun (first, count, _) =>
      let own := if j == ``Twin then ["same", "last"] else if j == ``Puts then ["last"] else []
      let own := if x.isAppOf ``Bind.bind || x.isAppOf ``Pure.pure || (← takesRest x) then ["map"]
      let some a ← proof.getAppArgs.findM? (fun x => notM x.mvarId!.isAssigned) | return
      let some proof ← getExprMVarAssignment? g | unreachable!
      let some x ← waiting.get | stuck m!"{fs} has no form with the parts {o}"
      let type ← forallTelescope (← getConstInfo k).type fun xs _ =>
      let variants ← variantsOf rows
      pure (m, (← named j (readerName m)) ++ rules own)
      pure (x, rules own)
      return (name.appendAfter s!"_{k.getString!}", type)
      return .waits (collectFVars {} a).fvarIds[0]!
      setEnv before
      solve (← mkFreshExprMVar (mkApp5 (mkConst ``Puts) α slots m a o)).mvarId!
      solveAll (← split g x)])
      stuck m!"the decoder may pick another line for {rows}"
      try add name type (← proof type solve { env with careful := true }) catch e =>
      try solve (← restate x (mkApp p l)) catch e =>
      tryLemmas g [``Covers.gets] none ++ (tryLemmas g (← named ``Covers "") none).map quietly
      unless ← likely a <||> holds a do stuck m!"this check is false: {a}"
    (x.run ⟨lines.toArray, sorted, ← IO.mkRef {}, ← IO.mkRef default, 0, false⟩)
    [last, cases, stuck m!"the reader {head} has no lemma in {j} that fits"])
    add name type <| ← proof type fun g => do
    alike a.appFn!.appArg! b.appFn!.appArg! <&&> alike a.appArg! b.appArg!
    discard (use g ``Every.nil)
    else if ← pure (args[k]!.isAppOf ``Operands.merge) <&&> takesRest m then
    else unless ← isDefEq a b do stuck m!"these differ: {type}"
    explain "no form in Encode/Map writes what this decoder line reads" first <| firstOf <|
    failure
    firstOf ([done g fs waiting] ++ (tryLemmas g (← named ``Done "") none).map quietly ++ [do
    firstOf (tryLemmas h (``Gets.undoes :: names) none)
    firstOf [do done (← use g ``Done.left).head! a waiting,
    for index in type.getAppArgs[info.numParams:] do
    for l in ← elements ls do
    g.assign (← mkEqRefl b)
    guard (j == ``Gets && !m.isAppOf ``Bind.bind && !m.isAppOf ``Pure.pure &&
    guard (j == ``Gets && m.isAppOf ``Bind.bind)
    h.assign (← mkEqRefl a)
    if b.isConstOf ``true then
    if let .recInfo r ← getConstInfo c then
    if let .str p s := n then
    if let some a := args.find? (·.hasFVar) then
    if let some part ← whnfUntil args[k]! (.str `X86.Encode (readerName m)) then
    if n == ``Twin.bind then
    let (first, count, variants, read) ← fieldsOf l
    let [h] ← use g ``Gets.last | unreachable!
    let [h] ← use g ``Selects.mk | unreachable!
    let args ← e.getAppArgs.pop.mapM (transform · fun x => do
    let before ← getEnv
    let c := ``Instr ++ c.getId
    let cases ← (← getConstInfoInduct family.constName!).ctors.mapM fun k => do
    let code ← number args[place]!
    let family := (← getConstInfo c).type.bindingDomain!
    let g ← goal (← mkAppM ``HAppend.hAppend #[a, b])
    let g ← restate g (mkApp2 (mkConst ``Covers) forms
    let lctx ← getLCtx
    let mut g := g
    let name := (`X86.Encode.decodes).str c.getString!
    let s ← Meta.saveState
    let some (_, a, b) := (← instantiateMVars (← h.getType)).eq? | unreachable!
    let some x := head.getAppArgs.reverse.find? (·.isFVar) | failure
    let some x ← waitsOn e | throwError "cannot list{indentExpr e}"
    let waiting ← IO.mkRef none
    let why ← if e.isRuntime then pure e.toMessageData else Prod.snd <$> deepest.get
    match ← view fs with
    mkApp2 (mkConst ``Every) (mkApp (mkConst ``Covers) (mkConst ``forms)) (mkConst ls))
    return ![``Bind.bind, ``Pure.pure, ``Operands.merge].contains c.name && !(← isIrreducible c.name)
    return (name, Expr.forallE `i family (goodFor (mkApp (mkConst c) (.bvar 0))) .default, cases)
    return (← getConstInfo n).type.getForallBody.appArg!.isAppOf ``join
    return .entry code (mkAppN (mkConst rows) (args.set! place (mkNatLit code))) (← merged e.appArg!)
    return .waits x
    solveAll (← split g x.fvarId!)
    solveAll (← use (← goal (mkApp2 (mkConst ``entry) rows type.appArg!)) ``Done.entry)
    solveAll (← use g n key)
    throwError
    try add name type (← MonadExcept.ofExcept task.get) catch _ =>
    try return ← way catch _ => s.restore
    unless ← isMatcherApp e do
    unless ← pure !(← read).careful <||> same a b do
    unless ← withReducible (isDefEq (type.getArg! k) (goal.getArg! k)) do failure
    unless ← withReducible (isDefEq o type.appArg!) <||> alike o type.appArg! do failure
    waiting.modify fun y => if y.all (fun y => (lctx.get! x).index < (lctx.get! y).index) then x else y
    | (``Bind.bind, #[_, _, _, _, x, _]) =>
    | .append a b => solveAll (← use (← goal (← mkAppM ``HAppend.hAppend #[a, b])) ``Good.append)
    | .entry code rows o =>
    | .nil => g.assign (mkApp (mkConst ``Good.nil) i)
    | .onlyIf test forms =>
    | .waits x => solveAll (← split g x)
    | _ =>
    | proveAll [goal all]
    ← rest.foldlM (fun p row => mkAppM ``Every.append #[p, mkConst row.1]) (mkConst first.1)
  (← named ``Puts (readerName m)).anyM fun n =>
  (← read).deepest.modify fun old => if old.1 < found.1 then found else old
  /-- Also run the checks that are otherwise left to the kernel. -/
  /-- The failure furthest into the proof. -/
  /-- The fields of each line. -/
  add (goal all).1 (goal all).2 <|
  careful : Bool
  checked : IO.Ref (Std.HashMap Expr Bool)
  deepest : IO.Ref (Nat × MessageData)
  depth : Nat
  else (a.getAppArgs.zip b.getAppArgs).allM fun (x, y) => isDefEq x y
  failure
  firstOf (tryLemmas g (← named ``Good "") (some 1) ++ [plain])
  firstOf (tryLemmas g names (key <|> some place) ++ tryLemmas g tails (some place) ++
  for (n, c) in (← getEnv).constants.map₁ do
  for (name, type) in goals, task in tasks do
  for (name, type, cases) in families do
  for way in ways.dropLast do
  g.assign (mkAppN c xs)
  g.assign h
  if (← read).careful || !rows.getAppArgs.contains first then return false
  if a.isAppOf ``Operands.merge then
  if b.hasMVar then stuck m!"undetermined: {b}"
  if e.isAppOf ``List.nil then return []
  if let (``HAppend.hAppend, #[_, _, _, _, a, b]) := ls.getAppFnArgs then parts a ++ [b] else [ls]
  if let (``Operands.merge, #[a, b]) := o.getAppFnArgs then a :: unmerged b else []
  if let .const c _ := e.getAppFn then
  if let .fvar x := e then return x
  if let .inductInfo info ← getConstInfo type.getAppFn.constName! then
  if let .proj _ _ s := e then return ← waitsOn s
  if let some k := key then
  if let some k := key then
  if let some value := (← (← read).checked.get)[b]? then return value
  if m.isAppOfArity ``Line.read 1 then readerOf ((← whnf m.appArg!).getArg! 3) else return m
  if slots.isMVar then slots.mvarId!.assign (← mkListLit (mkConst ``Slot) [])
  if type.isForall then return ← solve (← (← restate g type).intros).2
  instantiateMVars g
  lemmas : Std.HashMap (Name × String) (Array Name)
  let (``covers, #[_, first, _, variants, rows]) := b.getAppFnArgs | return false
  let (head, names) ← match m.getAppFnArgs with
  let (xs, _, type) ← forallMetaTelescope (← inferType c)
  let all := `X86.Decode ++ ls.getId
  let b ← if b.isAppOf ``join && !a.isAppOf ``join then merged b.appArg! else pure b
  let c ← mkConstWithFreshMVarLevels lemma
  let cases : M Unit := do
  let context ← readThe Meta.Context
  let deepest ← IO.mkRef default
  let deepest ← IO.mkRef default
  let e ← evaluate e
  let e ← whnf e
  let e ← whnfCore e
  let entry (rows : Name) (place : Nat) : MetaM Forms := do
  let env ← read
  let families ← cs.toList.mapM fun c => do
  let find ← Core.wrapAsync (fun type => (proof type solve env).run' context) none
  let first :: rest := (parts (← getConstInfo all).value!).filterMap (goal <$> ·.constName?)
  let found := ((← read).depth + 1, ← addMessageContext why)
  let g ← mkFreshExprSyntheticOpaqueMVar type
  let g ← restate g (mkAppN type.getAppFn args)
  let goal (fs : Expr) := restate g (mkApp2 (mkConst ``Good) i fs)
  let goal (fs : Expr) := restate g (mkAppN type.getAppFn (type.getAppArgs.set! 2 fs))
  let goal (ls : Name) := ((`X86.Encode.encodes).str ls.getString!,
  let goal := (← instantiateMVars (← g.getType)).headBeta
  let h ← mkFreshExprSyntheticOpaqueMVar type
  let j := type.getAppFn.constName!
  let l ← whnf line
  let last : M Unit := do
  let lines ← (← elements (mkConst ``lines)).mapM fieldsOf
  let m ← whnfCore (type.getArg! place)
  let m ← whnfCore m
  let mut args := type.getAppArgs.set! place m
  let mut lemmas : Std.HashMap (Name × String) (Array Name) := {}
  let openDecls := [`X86.Insn, `X86.Decode].map (.simple · [])
  let opens (_ : Meta.Config) (c : ConstantInfo) : CoreM Bool :=
  let plain : M Unit := do
  let rules (names : List String) : List Name := names.map j.str
  let slots ← instantiateMVars (type.getArg! (place - 1))
  let some n := (← evaluate e).rawNatLit? | throwError "not a number{indentExpr e}"
  let sorted := lemmas.map fun _ a => a.qsort fun a b => b.toString < a.toString
  let tails ← if m.isAppOf ``Bind.bind then named j "" else pure []
  let tasks ← goals.mapM fun (_, type) => EIO.asTask (find type)
  let type := (← instantiateMVars (← g.getType)).headBeta
  let type := (← instantiateMVars (← g.getType)).headBeta
  let type ← whnf (← x.getType)
  let value := (← evaluate b).isConstOf ``true
  lines : Array (Nat × Nat × Expr × Expr)
  match e.getAppFnArgs with
  match type.getAppFnArgs with
  match ← view fs with
  mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[mkConst ``Nat, mkConst ``Variant], rows]
  names.map fun n => do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b)
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
  proveAll (families.flatMap (·.2.2))
  proveAll (first :: rest)
  return ((← read).lemmas.getD (judgement, reader) #[]).toList
  return (collectFVars {} e).fvarIds[0]?
  return (← elements parts).foldr (mkApp2 (mkConst ``Operands.merge)) (mkConst ``blank)
  return (← g.cases x).toList.map (·.mvarId)
  return (← number (l.getArg! 0), ← number (l.getArg! 1), l.getArg! 2, ← readerOf (l.getArg! 3))
  return (← whnfCore (e.getArg! 1)) :: (← elements (e.getArg! 2))
  return h.mvarId!
  return n
  return value
  same variants (← variantsOf rows)
  tactic g.mvarId!
  tryCatchRuntimeEx (withReader ({ · with deepest }) x) fun e => do
  unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return false
  unless b.hasFVar do (← read).checked.modify (·.insert b value)
  unless e.isAppOfArity ``List.cons 3 do throwError "not a list{indentExpr e}"
  unless ← withCanUnfoldPred opens (isDefEq type goal) do failure
  ways.getLastD failure
  withOptions (Elab.async.set · false) (addDecl (.thmDecl { name, levelParams := [], type, value }))
  withReader ({ · with deepest }) x
  withTheReader Core.Context ({ · with maxHeartbeats := 0, currNamespace := `X86.Encode, openDecls })
  xs.toList.map (·.mvarId!) |>.filterM fun x => return !(← x.isAssigned) && (← isProp (← x.getType))
  | (``And, _) => solveAll (← use g ``And.intro)
  | (``Covers, #[forms, l]) =>
  | (``Done, #[_, _, fs, o]) =>
  | (``Encode.map4, #[_, _, _]) => entry ``map4Rows 0
  | (``Encode.op, #[_, _, _]) => entry ``opRows 0
  | (``Eq, #[_, a, b]) =>
  | (``Every, #[p, ls]) =>
  | (``Gets, _) | (``Undoes, _) => chain g type 3 none
  | (``Good, #[i, fs]) => good g i fs
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return .append a b
  | (``List.nil, _) => return .nil
  | (``onlyIf, #[a, b]) => return .onlyIf a b
  | (``Picks, _) => g.assumption
  | (``Puts, _) => chain g type 2 (some 4)
  | (``Selects, #[_, _, _, rows]) =>
  | (``Twin, _) => chain g type 2 (some 3)
  | (``vectorIf, #[_, _, _, _, _]) => entry ``vectorRows 2
  | .append a b =>
  | .const (.str _ s) _ => s
  | .entry _ rows o =>
  | .nil => failure
  | .onlyIf test forms => if ← holds test then done (← goal forms) forms waiting else failure
  | .waits x =>
  | _ =>
  | _ => ""
  | _ => stuck m!"no rule for {type}"
  | append (a b : Expr)
  | entry (code : Nat) (rows operands : Expr)
  | nil
  | onlyIf (test forms : Expr)
  | waits (x : FVarId)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `forms_decode C` proves that the forms of the instructions under constructor `C` decode to them,
/-- A failure names the opcode and the deepest step that failed. -/
/-- A form written like the line covers it. -/
/-- A way out, whose failure says nothing. -/
/-- Applies a lemma. Argument `key` must match as written. Returns the premises. -/
/-- One step along a reader. -/
/-- Proofs are found in parallel. One that the kernel rejects is sought again with care. -/
/-- The reader takes all the parts that are left. -/
/-- The same writers, with arguments that evaluate alike. -/
/-- The variable on which evaluation waits. -/
abbrev M := ReaderT Env MetaM
and `lines_encode ls` that what the lines read has a form. Both follow each line, reader by reader,
and use the lemmas named after the reader. -/
def add (name : Name) (type value : Expr) : MetaM Unit :=
def deeper (n : Nat) : M Unit → M Unit := withReader fun e => { e with depth := e.depth + n }
def evaluate (e : Expr) : MetaM Expr := do
def explain (what : String) (opcode : Nat) (x : M Unit) : M Unit := do
def fieldsOf (line : Expr) : MetaM (Nat × Nat × Expr × Expr) := do
def firstOf (ways : List (M Unit)) : M Unit := do
def goodFor (i : Expr) : Expr := mkApp2 (mkConst ``Good) i (mkApp (mkConst ``forms) i)
def holds (b : Expr) : M Bool := do
def likely (b : Expr) : M Bool := do
def merged (parts : Expr) : MetaM Expr :=
def named (judgement : Name) (reader : String) : M (List Name) :=
def number (e : Expr) : MetaM Nat := do
def proof (type : Expr) (tactic : MVarId → M Unit) : M Expr := do
def proveAll (goals : List (Name × Expr)) : M Unit := do
def quietly (x : M Unit) : M Unit := do
def readerName (m : Expr) : String := match m.getAppFn with
def restate (g : MVarId) (type : Expr) : MetaM MVarId := do
def run {α : Type} (x : M α) : MetaM α := do
def same (a b : Expr) : MetaM Bool := do
def stuck {α : Type} (why : MessageData) : M α := do
def takesRest (m : Expr) : M Bool := do
def use (g : MVarId) (lemma : Name) (key : Option Nat := none) : MetaM (List MVarId) := do
def variantsOf (rows : Expr) : MetaM Expr := do
end
end X86.Encode.Prover
inductive Forms
module
mutual
namespace X86.Encode.Prover
open Lean Meta Elab Decode
partial def alike (a b : Expr) : M Bool := do
partial def chain (g : MVarId) (type : Expr) (place : Nat) (key : Option Nat) : M Unit := do
partial def done (g : MVarId) (fs : Expr) (waiting : IO.Ref (Option FVarId)) : M Unit := do
partial def elements (e : Expr) : MetaM (List Expr) := do
partial def good (g : MVarId) (i fs : Expr) : M Unit := do
partial def parts (ls : Expr) : List Expr :=
partial def readerOf (m : Expr) : MetaM Expr := do
partial def solve (g : MVarId) : M Unit := g.withContext do
partial def solveAll (gs : List MVarId) : M Unit := deeper 1 (gs.forM solve)
partial def split (g : MVarId) (x : FVarId) : MetaM (List MVarId) := g.withContext do
partial def tryLemmas (g : MVarId) (names : List Name) (key : Option Nat) : List (M Unit) :=
partial def unmerged (o : Expr) : List Expr :=
partial def view (e : Expr) : MetaM Forms := do
partial def waitsOn (e : Expr) : MetaM (Option FVarId) := do
public import X86.Encode.Encoder
public import X86.Proofs.Encode.GetsRow
public import X86.Proofs.Encode.PutsRow
public import X86.Proofs.Encode.Rows
public meta import Lean
public meta section
scoped elab "forms_decode " cs:ident* : command => Command.liftTermElabM do run do
scoped elab "lines_encode " ls:ident : command => Command.liftTermElabM do run do
structure Env where
