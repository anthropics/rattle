




























































    (exact : Bits n) : Sem (Bits n) := do
    f a
    first
    forM f rest
    let b ← f a
    let bs ← mapM f rest
    let x ← anyBits n
    modifyRegs fun _ => x.2
    pure (b :: bs)
    pure fun _ => x
    pure x.1
    raise e
  (m ⟨c, r⟩ r).bind fun x => .ret x.2
  /-- The registers when the instruction began. -/
  ask (.persist f)
  bind m f := fun c r => (m c r).bind fun x => f x.1 c x.2
  cpu : CpuModel
  else do pure ((← cpu).result u n)
  if (← cpu).has .hypervisor then anyBool else shows d
  if matters then usually d usual else pure false
  if ← shows (.free u) then do
  let _ ← m
  let r ← regs
  let usual := (← cpu).hasQuirk q
  let x := (← cpu).result f n inputs
  lift (Prog.par order (← detach x) (← detach y))
  lift (Prog.parAll order (← Sem.mapM detach ms))
  m
  match q.liftedBy with
  match ← attempt (do return (← m, ← regs)) with
  modifyRegs f
  modifyRegs fun _ => r
  onFault m fun e => do
  persist fun _ => r
  pure ()
  pure (Bits.ofNat n (← anyUpTo (2 ^ n - 1)))
  pure (if ok x then x else exact)
  pure (rest.getD (← anyUpTo rest.length) first)
  pure a := fun _ r => .ret (a, r)
  Sem.forM modifyRegs (← parAll changes)
  start : Regs
  when (!(← showsIf d matters)) m
  when (← regs).virt.inGuest (ask (.virt (.notify x)))
  when matters (whenQuirk q m)
  when matters (whenShown d m)
  | .inl e => handler e
  | .inr x => do
  | [] => pure ()
  | [] => pure []
  | a :: rest => do
  | a :: rest => do
  | none => pure usual
  | some d => usually d usual
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## How chips differ -/
/-! ## Interleaving -/
/-! ## Registers -/
/-! ## Requests and exits -/
/-! ## Results that are left open -/
/-! ## Sequencing and catching faults -/
/-! The monad instructions are written in: reader for what is fixed during an instruction, state for
/-- `none` if `m` faults or is stuck. Register changes are dropped. -/
/-- `shows d` if it `matters`, and otherwise false without asking. -/
/-- `shows d`, but either answer under a hypervisor, which may carry out the step itself. -/
/-- `usually d usual` if it `matters`, and otherwise false. -/
/-- A change that survives a later fault. -/
/-- An undefined result as a function of the inputs: the processor's own, or any constant. -/
/-- As `maybe`, but the answer `false` runs `m`. -/
/-- As `parUnder`, for a list. -/
/-- Computations whose accesses may interleave, each returning its change to the registers. -/
/-- Instruction semantics: a tree over a working copy of the registers. -/
/-- Return a fault instead of raising it. Register changes are dropped. -/
/-- Run `m` on a copy of the working registers, and drop its changes to them. -/
/-- Run `m` with registers `r`, and drop its register changes. -/
/-- Run `m`, which may fault, and drop its result. -/
/-- Run `m`. If it faults, `first` runs before the fault is raised. -/
/-- Run `m`. If it faults, drop its register changes and run the handler. -/
/-- Save the working registers, so a later trap sees a completed instruction. -/
/-- The `usual` answer, or under `d` the opposite. -/
/-- The processor's own value for `f`. A value that is not `ok` is replaced by `exact`. -/
/-- The tree of a computation on the current registers. Its changes to the working copy are
/-- Two computations whose accesses may interleave under `order`. Register changes are dropped. -/
/-- Whether the processor follows `q`: chips of `q.vendor` do and others do not, and the reverse
@[expose] public section
@[inline] def cpu : Sem CpuModel := fun c r => .ret (c.cpu, r)
@[inline] def lift (t : Prog α) : Sem α := fun _ r => t.bind fun a => .ret (a, r)
@[inline] def modifyRegs (f : Regs → Regs) : Sem Unit := fun _ r => .ret ((), f r)
@[inline] def quirk (q : Quirk) : Sem Bool := do
@[inline] def regs : Sem Regs := fun _ r => .ret (r, r)
@[inline] def startRegs : Sem Regs := fun c r => .ret (c.start, r)
@[inline] def when (b : Bool) (m : Sem Unit) : Sem Unit := if b then m else pure ()
abbrev anyBoolIf (matters : Bool) : Sem Bool := if matters then anyBool else pure false
abbrev anyUpTo (bound : Nat) : Sem Nat := lift (Prog.anyUpTo bound)
abbrev beforeFault (m : Sem α) (first : Sem Unit) : Sem α :=
abbrev toOption (m : Sem α) : Sem (Option α) := do lift (Prog.toOption (← detach m))
abbrev unlessShownBare (d : Choice) (m : Sem Unit) : Sem Unit := do when (!(← showsBare d)) m
abbrev unlessShownIf (d : Choice) (matters : Bool) (m : Sem Unit) : Sem Unit := do
abbrev whenQuirkIf (q : Quirk) (matters : Bool) (m : Sem Unit) : Sem Unit :=
abbrev whenShownIf (d : Choice) (matters : Bool) (m : Sem Unit) : Sem Unit :=
def anyBits (n : Nat) : Sem (Bits n) := do
def anyBool : Sem Bool := lift Prog.anyBool
def anyOf (first : α) (rest : List α) : Sem α := do
def ask (q : Req) : Sem q.Ans := lift (Prog.request q)
def askPlatform (q : PlatformReq) : Sem q.Ans := ask (.platform q)
def attempt (m : Sem α) : Sem (Sum Exception α) := do lift (Prog.attempt (← detach m))
def boundedResult (f : ChipResult) (inputs : List Nat) {n : Nat} (ok : Bits n → Bool)
def commit : Sem Unit := do
def detach (m : Sem α) : Sem (Prog α) := fun c r => .ret ((m c r).bind fun x => .ret x.1, r)
def forM (f : α → Sem Unit) : List α → Sem Unit
def mapM (f : α → Sem β) : List α → Sem (List β)
def maybe (m : Sem Unit) : Sem Unit := do when (← anyBool) m
def maySkip (m : Sem Unit) : Sem Unit := do when (!(← anyBool)) m
def notifyHost (x : GuestNotice) : Sem Unit := do
def onFault (m : Sem α) (handler : Exception → Sem α) : Sem α := do
def par (x : Sem α) (y : Sem β) : Sem (α × β) := parUnder .accessesReorder x y
def parAll (ms : List (Sem α)) : Sem (List α) := parAllUnder .accessesReorder ms
def parAllUnder (order : Choice) (ms : List (Sem α)) : Sem (List α) := do
def parModify (changes : List (Sem (Regs → Regs))) : Sem Unit := do
def parUnder (order : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) := do
def persist (f : Regs → Regs) : Sem Unit := do
def quirkIf (q : Quirk) (matters : Bool) : Sem Bool := if matters then quirk q else pure false
def raise (e : Exception) : Sem α := lift (.exit (.raise e))
def raiseIf (b : Bool) (e : Exception) : Sem Unit := when b (raise e)
def run (m : Sem Unit) (c : CpuModel) (r : Regs) : Prog Regs :=
def scratch (m : Sem α) : Sem α := do lift (← detach m)
def Sem (α : Type) : Type := Sem.Env → Regs → Prog (α × Regs)
def shows (d : Choice) : Sem Bool := lift (Prog.shows d)
def showsBare (d : Choice) : Sem Bool := do
def showsIf (d : Choice) (matters : Bool) : Sem Bool := if matters then shows d else pure false
def stop (s : Stop) : Sem α := lift (.exit (.stop s))
def stuck (reason : Unmodelled) : Sem α := lift (.exit (.stuck reason))
def undefinedResult (u : ChipResult) (n : Nat) : Sem (List Nat → Bits n) := do
def unlessShown (d : Choice) (m : Sem Unit) : Sem Unit := do when (!(← shows d)) m
def usually (d : Choice) (usual : Bool) : Sem Bool := do pure (usual != (← shows d))
def usuallyIf (d : Choice) (usual matters : Bool) : Sem Bool :=
def void (m : Sem α) : Sem Unit := do
def whenQuirk (q : Quirk) (m : Sem Unit) : Sem Unit := do when (← quirk q) m
def whenShown (d : Choice) (m : Sem Unit) : Sem Unit := do when (← shows d) m
def withRegs (r : Regs) (m : Sem α) : Sem α := scratch do
dropped; a `persist` inside still changes the saved copy. -/
end Sem
end X86
instance : Monad Sem where
instruction completes and is dropped if it faults; `persist` changes the saved copy early. -/
module
namespace Sem
namespace X86
public import X86.Config.Quirk
public import X86.Machine.Prog
public import X86.Sem.Interleave
structure Sem.Env where
the registers, over `Prog`. The registers are a working copy. It replaces the saved copy when the
variable {α β : Type}
where `q.liftedBy` is shown. -/
