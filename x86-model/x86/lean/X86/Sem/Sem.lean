-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Machine.Prog
public import X86.Sem.Interleave

/-! The monad instructions are written in: reader for what is fixed during an instruction, state for
the registers, over `Prog`. The registers are a working copy. It replaces the saved copy when the
instruction completes and is dropped if it faults; `persist` changes the saved copy early. -/

@[expose] public section
namespace X86

structure Sem.Env where
  cpu : CpuModel
  /-- The registers when the instruction began. -/
  start : Regs

/-- Instruction semantics: a tree over a working copy of the registers. -/
def Sem (α : Type) : Type := Sem.Env → Regs → Prog (α × Regs)

instance : Monad Sem where
  pure a := fun _ r => .ret (a, r)
  bind m f := fun c r => (m c r).bind fun x => f x.1 c x.2

namespace Sem

variable {α β : Type}

/-! ## Registers -/

def run (m : Sem Unit) (c : CpuModel) (r : Regs) : Prog Regs :=
  (m ⟨c, r⟩ r).bind fun x => .ret x.2

@[inline] def lift (t : Prog α) : Sem α := fun _ r => t.bind fun a => .ret (a, r)

@[inline] def cpu : Sem CpuModel := fun c r => .ret (c.cpu, r)
@[inline] def startRegs : Sem Regs := fun c r => .ret (c.start, r)
@[inline] def regs : Sem Regs := fun _ r => .ret (r, r)
@[inline] def modifyRegs (f : Regs → Regs) : Sem Unit := fun _ r => .ret ((), f r)

/-- The tree of a computation on the current registers. Its changes to the working copy are
dropped; a `persist` inside still changes the saved copy. -/
def detach (m : Sem α) : Sem (Prog α) := fun c r => .ret ((m c r).bind fun x => .ret x.1, r)

/-- Run `m` on a copy of the working registers, and drop its changes to them. -/
def scratch (m : Sem α) : Sem α := do lift (← detach m)

/-- Run `m` with registers `r`, and drop its register changes. -/
def withRegs (r : Regs) (m : Sem α) : Sem α := scratch do
  modifyRegs fun _ => r
  m

/-! ## Requests and exits -/

def ask (q : Req) : Sem q.Ans := lift (Prog.request q)
def askPlatform (q : PlatformReq) : Sem q.Ans := ask (.platform q)
def raise (e : Exception) : Sem α := lift (.exit (.raise e))
def stop (s : Stop) : Sem α := lift (.exit (.stop s))
def stuck (reason : Unmodelled) : Sem α := lift (.exit (.stuck reason))

/-- A change that survives a later fault. -/
def persist (f : Regs → Regs) : Sem Unit := do
  ask (.persist f)
  modifyRegs f

/-- Save the working registers, so a later trap sees a completed instruction. -/
def commit : Sem Unit := do
  let r ← regs
  persist fun _ => r

/-! ## Sequencing and catching faults -/

@[inline] def when (b : Bool) (m : Sem Unit) : Sem Unit := if b then m else pure ()
def raiseIf (b : Bool) (e : Exception) : Sem Unit := when b (raise e)

/-- Run `m`, which may fault, and drop its result. -/
def void (m : Sem α) : Sem Unit := do
  let _ ← m
  pure ()

def mapM (f : α → Sem β) : List α → Sem (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← mapM f rest
    pure (b :: bs)

def forM (f : α → Sem Unit) : List α → Sem Unit
  | [] => pure ()
  | a :: rest => do
    f a
    forM f rest

/-- Return a fault instead of raising it. Register changes are dropped. -/
def attempt (m : Sem α) : Sem (Sum Exception α) := do lift (Prog.attempt (← detach m))

/-- `none` if `m` faults or is stuck. Register changes are dropped. -/
abbrev toOption (m : Sem α) : Sem (Option α) := do lift (Prog.toOption (← detach m))

/-- Run `m`. If it faults, drop its register changes and run the handler. -/
def onFault (m : Sem α) (handler : Exception → Sem α) : Sem α := do
  match ← attempt (do return (← m, ← regs)) with
  | .inl e => handler e
  | .inr x => do
    modifyRegs fun _ => x.2
