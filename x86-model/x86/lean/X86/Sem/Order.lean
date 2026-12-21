


















    let (a, later) ← parUnder order x (attempt y)
    let x ← inTurn d m (allInTurn d rest)
    match (y.bind (·.find? (overlap loc ·.loc))).filter (loc.all ·.loc.contains) with
    match later with
    parAllUnder .loadsReorder (ks.map fun k => do pure (k, (← attempt (f k)).getRight?))
    pure (x.1 :: x.2)
    reusing (void (parAllUnder .loadsReorder (reads.map toOption))) m
    reusing (x.map (·.filter (!overlap loc ·.loc))) ahead (k v)
    Sem (List (Nat × Option α)) := do
    | .inl e => raise e
    | .inr b => pure (a, b)
    | false => resume x (.ask q k)
    | none => .ask (.load loc) fun v => reusing (y.map (·.filter (!overlap loc ·.loc))) rest (k v)
    | some b => reusing y rest (k (Bits.ofBytes _ (loc.map (byteAfter · 0#8 b))))
    | true => .ask q fun a => advance (x.after q a) (k a) resume
  else m
  if !(← showsIf d (!ks.isEmpty)) then pure (ks.map fun k => (k, none)) else
  if ← shows .loadsReorder then onFault loose fun _ => ordered else ordered
  if ← shows .loadsReorder then pure ((← attempt m).getRight?.getD early) else pure early
  if ← shows d then parUnder order x y else do
  if ← showsIf .loadsReorder (reads.length != 0 && !(← regs).virt.inVmxGuest) then
  inTurnUnder .accessesReorder d x y
  inTurnUnder .loadsReorder d x y
  match early.2 with
  | .ask (.fence .drain) k => .ask (.fence .drain) k
  | .ask (.load loc) k => ahead.advance x fun y rest =>
  | .ask (.rmw .implicit loc f) k => .ask (.rmw .implicit loc f) fun v =>
  | .ask (.rmw .lock loc f) k => .ask (.rmw .lock loc f) k
  | .ask (.store kind bytes) k => .ask (.store kind bytes) k
  | .ask q k => .ask q fun a => reusing x ahead (k a)
  | .ask q k, resume => anyBool.bind fun
  | .load loc, v => x.map (loc.place v :: ·)
  | .translate _ acc, .ok _ => if acc.isUser && !acc.isShadow then x else some (x.getD [])
  | [] => pure []
  | _, _ => x
  | m :: rest => do
  | none => f early.1
  | some x => pure x
  | t => t
  | t, resume => resume x t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Accesses of one instruction that may come in any order, while their faults come in turn. -/
/-- `ahead` may advance before each load, which takes the newest early bytes at its place if they
/-- A load on which no address depends may come after its turn. `m` repeats it. -/
/-- As `inTurn`, for a list. -/
/-- As `inTurn`, for the loads of two parts of one operand. -/
/-- As `par`, but a fault of `y` waits for `x` except under `d`. -/
/-- As `parUnder`, but a fault of `y` waits for `x` except under `d`. -/
/-- Bytes loaded early, newest first: `none` until memory that is not plain user memory is met. -/
/-- Each of `reads`, whose addresses are known already, may be begun once before any load of `m`,
/-- Make any number of a tree's requests, noting the loads, and resume with the rest. -/
/-- The loads may come as in `loose`, but a fault is found as in `ordered`. Accessed flags that
/-- The value loaded ahead, or else a load now. -/
/-- Under `d`, loads may be made before their turn. One that faults is made again in its turn. -/
@[expose] public section
`loose` set before its fault stay set. -/
abbrev Early := Option (List Bytes)
also if `m` never needs it. In a VMX guest such a read could exit, so none is made. -/
cover it. A store, lock or drain ends this. -/
def allInTurn (d : Choice) : List (Sem α) → Sem (List α)
def Early.after (x : Early) : (q : Req) → q.Ans → Early
def faultsInOrder (loose ordered : Sem α) : Sem α := do
def inTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
def inTurnUnder (order d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) := do
def loadAhead (d : Choice) (f : Nat → Sem α) (ks : List Nat) :
def loadInTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
def loadLate (early : α) (m : Sem α) : Sem α := do
def orLoad (f : Nat → Sem α) (early : Nat × Option α) : Sem α :=
def Prog.advance (x : Early) : Prog β → (Early → Prog β → Prog α) → Prog α
def Prog.reusing (x : Early) (ahead : Prog β) : Prog α → Prog α
def readingAhead (reads : List (Sem Unit)) (m : Sem Unit) : Sem Unit := do
def reusing (ahead m : Sem Unit) : Sem Unit := fun c r => Prog.reusing none (ahead c r) (m c r)
end Sem
end X86
module
namespace Sem
namespace X86
public import X86.Sem.Sem
variable {α β : Type}
