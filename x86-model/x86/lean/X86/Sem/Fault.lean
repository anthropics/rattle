






















  gpIf (!(← cpu).canonical v)
  let disabled := needed &&& (← regs).xfd
  let r ← regs
  mayRequireCpl0
  pure v
  raiseIf (disabled != 0#64) (.xfd disabled)
  ud
  when ((← cpu).has .hypervisor && r.cpl == ring0 && !r.efer.svme) (maybe (stuck .system))
  | none => stuck .system
  | some a => pure a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Common faults and checks. Privilege level 0 is the kernel and 3 is user code. -/
/-- A hypervisor may pass on the exit of an instruction that it hides. -/
/-- Fault if XFD disables one of the state components `needed`. SDM 1 13.14. -/
/-- For values the manuals neither clearly allow nor clearly refuse. -/
/-- Under a hypervisor outside the model, user code may fault on privilege before #UD. -/
/-- Under a hypervisor the real EFER.SVME is set, so a kernel need not fault where SVM is off.
@[expose] public section
abbrev alignmentFault {α : Type} : Sem α := raise (.alignmentCheck false)
abbrev gp {α : Type} : Sem α := raise (.generalProtection .zero)
abbrev nmIf (disabled : Bool) : Sem Unit := raiseIf disabled .deviceNotAvailable
abbrev stuckIf (b : Bool) : Sem Unit := when b (stuck .system)
abbrev ud {α : Type} : Sem α := raise .invalidOpcode
abbrev udIf (b : Bool) : Sem Unit := raiseIf b .invalidOpcode
def checkHiddenSvm : Sem Unit := do
def checkXfd (needed : Bits 64) : Sem Unit := do
def gpIf (violated : Bool) : Sem Unit := raiseIf violated (.generalProtection .zero)
def mayGpIf (doubtful : Bool) : Sem Unit := when doubtful (maybe gp)
def mayRequireCpl0 : Sem Unit := do when ((← cpu).has .hypervisor) (maybe requireCpl0)
def orStuck {α : Type} : Option α → Sem α
def requireCanonical (v : Bits 64) : Sem (Bits 64) := do
def requireCpl0 : Sem Unit := do gpIf ((← regs).cpl != ring0)
def requireTsc : Sem Unit := do when (← regs).cr4.tsd requireCpl0
def stuckUnless (b : Bool) : Sem Unit := stuckIf !b
def udIn8086Mode : Sem Unit := do udIf (← regs).in8086Mode
def udUnlessHidden : Sem Unit := do if (← cpu).has .hypervisor then maybe udWithoutVm else ud
def udWithoutVm : Sem Unit := do
end X86.Sem
module
namespace X86.Sem
public import X86.Sem.Sem
public import X86.State.Mode
What it does instead is not modelled. -/
