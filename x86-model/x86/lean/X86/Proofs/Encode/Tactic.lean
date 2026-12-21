-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public meta import Lean
public import X86.Encode.Encoder
public import X86.Proofs.Encode.Rows
public import X86.Proofs.Encode.GetsRow
public import X86.Proofs.Encode.PutsRow

/-! `forms_decode C` proves that the forms of the instructions under constructor `C` decode to them,
and `lines_encode ls` that what the lines read has a form. Both follow each line, reader by reader,
and use the lemmas named after the reader. -/

public meta section
namespace X86.Encode.Prover
open Lean Meta Elab Decode

structure Env where
  /-- The fields of each line. -/
  lines : Array (Nat × Nat × Expr × Expr)
  lemmas : Std.HashMap (Name × String) (Array Name)
  checked : IO.Ref (Std.HashMap Expr Bool)
  /-- The failure furthest into the proof. -/
  deepest : IO.Ref (Nat × MessageData)
  depth : Nat
  /-- Also run the checks that are otherwise left to the kernel. -/
  careful : Bool

abbrev M := ReaderT Env MetaM

def stuck {α : Type} (why : MessageData) : M α := do
  let found := ((← read).depth + 1, ← addMessageContext why)
  (← read).deepest.modify fun old => if old.1 < found.1 then found else old
  failure

def deeper (n : Nat) : M Unit → M Unit := withReader fun e => { e with depth := e.depth + n }

/-- A way out, whose failure says nothing. -/
def quietly (x : M Unit) : M Unit := do
  let deepest ← IO.mkRef default
  withReader ({ · with deepest }) x

def evaluate (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))

def same (a b : Expr) : MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b)

def number (e : Expr) : MetaM Nat := do
  let some n := (← evaluate e).rawNatLit? | throwError "not a number{indentExpr e}"
  return n

def holds (b : Expr) : M Bool := do
  if b.hasMVar then stuck m!"undetermined: {b}"
  if let some value := (← (← read).checked.get)[b]? then return value
  let value := (← evaluate b).isConstOf ``true
  unless b.hasFVar do (← read).checked.modify (·.insert b value)
  return value

def variantsOf (rows : Expr) : MetaM Expr := do
  mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[mkConst ``Nat, mkConst ``Variant], rows]

/-- A form written like the line covers it. -/
def likely (b : Expr) : M Bool := do
  let (``covers, #[_, first, _, variants, rows]) := b.getAppFnArgs | return false
  if (← read).careful || !rows.getAppArgs.contains first then return false
  same variants (← variantsOf rows)

partial def elements (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "not a list{indentExpr e}"
  return (← whnfCore (e.getArg! 1)) :: (← elements (e.getArg! 2))

partial def readerOf (m : Expr) : MetaM Expr := do
  let m ← whnfCore m
  if m.isAppOfArity ``Line.read 1 then readerOf ((← whnf m.appArg!).getArg! 3) else return m

def fieldsOf (line : Expr) : MetaM (Nat × Nat × Expr × Expr) := do
  let l ← whnf line
  return (← number (l.getArg! 0), ← number (l.getArg! 1), l.getArg! 2, ← readerOf (l.getArg! 3))

def run {α : Type} (x : M α) : MetaM α := do
  let lines ← (← elements (mkConst ``lines)).mapM fieldsOf
  let mut lemmas : Std.HashMap (Name × String) (Array Name) := {}
  for (n, c) in (← getEnv).constants.map₁ do
    if let .str p s := n then
      if (c.isTheorem || c.isAxiom) && (`X86.Encode).isPrefixOf p && !n.isInternalDetail then
        let key := if p.getString! == "Row" then (p.getPrefix, "") else (p, (s.splitOn "_").head!)
        lemmas := lemmas.alter key fun a => some ((a.getD #[]).push n)
  let sorted := lemmas.map fun _ a => a.qsort fun a b => b.toString < a.toString
  let openDecls := [`X86.Insn, `X86.Decode].map (.simple · [])
  withTheReader Core.Context ({ · with maxHeartbeats := 0, currNamespace := `X86.Encode, openDecls })
    (x.run ⟨lines.toArray, sorted, ← IO.mkRef {}, ← IO.mkRef default, 0, false⟩)

def named (judgement : Name) (reader : String) : M (List Name) :=
  return ((← read).lemmas.getD (judgement, reader) #[]).toList

def readerName (m : Expr) : String := match m.getAppFn with
  | .const (.str _ s) _ => s
  | _ => ""

def firstOf (ways : List (M Unit)) : M Unit := do
  for way in ways.dropLast do
    let s ← Meta.saveState
    try return ← way catch _ => s.restore
  ways.getLastD failure

/-- A failure names the opcode and the deepest step that failed. -/
def explain (what : String) (opcode : Nat) (x : M Unit) : M Unit := do
  let deepest ← IO.mkRef default
  tryCatchRuntimeEx (withReader ({ · with deepest }) x) fun e => do
    let why ← if e.isRuntime then pure e.toMessageData else Prod.snd <$> deepest.get
    throwError
      "opcode {(String.ofList (Nat.toDigits 16 opcode)).toUpper}: {what}.\nLast step: {why}"

/-- Applies a lemma. Argument `key` must match as written. Returns the premises. -/
def use (g : MVarId) (lemma : Name) (key : Option Nat := none) : MetaM (List MVarId) := do
  let c ← mkConstWithFreshMVarLevels lemma
  let (xs, _, type) ← forallMetaTelescope (← inferType c)
  let goal := (← instantiateMVars (← g.getType)).headBeta
  if let some k := key then
    unless ← withReducible (isDefEq (type.getArg! k) (goal.getArg! k)) do failure
  let opens (_ : Meta.Config) (c : ConstantInfo) : CoreM Bool :=
    return ![``Bind.bind, ``Pure.pure, ``Operands.merge].contains c.name && !(← isIrreducible c.name)
  unless ← withCanUnfoldPred opens (isDefEq type goal) do failure
  g.assign (mkAppN c xs)
  xs.toList.map (·.mvarId!) |>.filterM fun x => return !(← x.isAssigned) && (← isProp (← x.getType))

def restate (g : MVarId) (type : Expr) : MetaM MVarId := do
  let h ← mkFreshExprSyntheticOpaqueMVar type
  g.assign h
  return h.mvarId!

/-- The variable on which evaluation waits. -/
partial def waitsOn (e : Expr) : MetaM (Option FVarId) := do
  let e ← evaluate e
  if let .fvar x := e then return x
  if let .proj _ _ s := e then return ← waitsOn s
  if let .const c _ := e.getAppFn then
    if let .recInfo r ← getConstInfo c then
      if let some x ← waitsOn (e.getArg! r.getMajorIdx) then return x
  return (collectFVars {} e).fvarIds[0]?

partial def split (g : MVarId) (x : FVarId) : MetaM (List MVarId) := g.withContext do
  let type ← whnf (← x.getType)
  if let .inductInfo info ← getConstInfo type.getAppFn.constName! then
    for index in type.getAppArgs[info.numParams:] do
      if index.hasFVar && !index.isFVar then return ← split g (collectFVars {} index).fvarIds[0]!
  return (← g.cases x).toList.map (·.mvarId)

def merged (parts : Expr) : MetaM Expr :=
  return (← elements parts).foldr (mkApp2 (mkConst ``Operands.merge)) (mkConst ``blank)

partial def unmerged (o : Expr) : List Expr :=
  if let (``Operands.merge, #[a, b]) := o.getAppFnArgs then a :: unmerged b else []

/-- The reader takes all the parts that are left. -/
def takesRest (m : Expr) : M Bool := do
  (← named ``Puts (readerName m)).anyM fun n =>
    return (← getConstInfo n).type.getForallBody.appArg!.isAppOf ``join

inductive Forms
  | nil
  | append (a b : Expr)
  | onlyIf (test forms : Expr)
  | entry (code : Nat) (rows operands : Expr)
  | waits (x : FVarId)

partial def view (e : Expr) : MetaM Forms := do
  let e ← whnfCore e
  let entry (rows : Name) (place : Nat) : MetaM Forms := do
    let args ← e.getAppArgs.pop.mapM (transform · fun x => do
      let field := (← getProjectionFnInfo? x.getAppFn.constName).any (!·.fromClass)
      if field then return .done (← whnfR x) else return .continue)
    if let some a := args.find? (·.hasFVar) then
      return .waits (collectFVars {} a).fvarIds[0]!
    let code ← number args[place]!
    return .entry code (mkAppN (mkConst rows) (args.set! place (mkNatLit code))) (← merged e.appArg!)
  match e.getAppFnArgs with
  | (``List.nil, _) => return .nil
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return .append a b
  | (``onlyIf, #[a, b]) => return .onlyIf a b
  | (``Encode.op, #[_, _, _]) => entry ``opRows 0
  | (``Encode.map4, #[_, _, _]) => entry ``map4Rows 0
  | (``vectorIf, #[_, _, _, _, _]) => entry ``vectorRows 2
  | _ =>
    unless ← isMatcherApp e do
      if let some e ← unfoldDefinition? e then return ← view e
    let some x ← waitsOn e | throwError "cannot list{indentExpr e}"
    return .waits x

mutual

partial def solveAll (gs : List MVarId) : M Unit := deeper 1 (gs.forM solve)

partial def tryLemmas (g : MVarId) (names : List Name) (key : Option Nat) : List (M Unit) :=
  names.map fun n => do
    solveAll (← use g n key)
    if n == ``Twin.bind then
      let some proof ← getExprMVarAssignment? g | unreachable!
      let some a ← proof.getAppArgs.findM? (fun x => notM x.mvarId!.isAssigned) | return
      let first ← instantiateMVars (← inferType (proof.getRevArg! 3))
      let #[α, slots, m, o] := first.getAppArgs | unreachable!
      solve (← mkFreshExprMVar (mkApp5 (mkConst ``Puts) α slots m a o)).mvarId!
