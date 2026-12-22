








    claimShadow (← new.read (new.afterFields + 1)) framed .taskTokenBlockChecked new.invalidTss
    freeToken r (← mayNarrow (r.ssp + 24#64))
    freeToken r r.ssp
    let frame ← ShadowFrame.read
    let framed ← leavesFrame caller
    let ssp := (frame.map (·.ssp)).getD (← mayNarrow (r.cet.plSsp.get ring3))
    maybe commit
    pure (some frame)
    pure none
    raiseIf (ssp.toNat % 4 != 0 || (← regs).sspTooHigh) (.controlProtection .farReturn)
    setSsp ssp
    when framed (Sem.forM (pushShadowFrame · 0#48 true) caller.toList)
  else do
  if !r.inUserMode && (← new.resumesInUserMode) then do
  let (rflags, cs) ← par (t.read (t.slotOf .flags)) (t.readSelector (t.slotOf (.selector .cs)))
  let r ← regs
  let r ← regs
  pure ((SystemFlags.ofBits rflags).vm || cs.rpl == ring3)
  raiseIf (!frame.all (·.returnsTo r 0#48)) (.controlProtection .farReturn)
  setTracker .waiting
  when (← regs).shadowActive do
  when r.shadowActive do
  | none => pure false
  | some old => do pure ((← hadShadow old) && !(← leavesUser old))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Each task has a shadow stack that starts at a token. A call leaves its frame there, and IRET
/-- A call from user code to the kernel leaves no frame. -/
/-- IRET frees the stack while the old address space is loaded. A return from the kernel to user
/-- The address of the token follows the slot with the trap bit. -/
@[expose] public section
code finds no frame. -/
def claimShadowStack (new : Tss) (caller : Option Regs) : Sem Unit := do
def leavesFrame : Option Regs → Sem Bool
def restoreShadow (frame : Option ShadowFrame) : Sem Unit := do
def resumesInUserMode (t : Tss) : Sem Bool := do
def unwindShadow (new : Tss) : Sem (Option ShadowFrame) := do
end Tss
end X86
module
namespace Tss
namespace X86
open Sem
public import X86.Delivery.TaskState
public import X86.Sem.ShadowFrame
takes it back. SDM 3A 10.3, APM 2 12.3.2. -/
