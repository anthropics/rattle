-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Virtual8086
public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.ApicAccess

/-! What a guest is owed between instructions. SDM 3C 28.2, 28.5, 29.6 and 29.7. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- An event that stands for an instruction returns to `next`. -/
def Virt.deliverSoftware (e : Interrupt) (next : Bits 64) : Sem Unit := do
  modifyRegs fun r => { r with rip := next, interruptShadow := .none }
  watchingAccesses .debugTrapsInexact (Delivery.enter e)

namespace VmxGuest
variable (g : VmxGuest)

/-- Vectors above 20 are benign, and so is 20 where #VE does not exist (SDM 3C 29.6.1.1), which a
hypervisor may hide. Vector 21 may be contributory. -/
def injectedClass (vector : Nat) : Sem ExceptionClass := do
  let used := vector <ᵇ 20 || (vector == 20 && (← cpu).vmx.hasField eptpIndex)
  let counts ← showsIf .injectedControlFaultCounts (vector == 21)
  let hidden ← anyBoolIf (vector == 20 && (← cpu).has .hypervisor)
  pure (if used || counts || hidden then .ofVector vector else .benign)

def injectException (event : EventWord) : Sem Unit := do
  let exceptionClass ← injectedClass event.vector.toNat
  Delivery.run (.injected ⟨.exception, event.vector, event.errorCode, exceptionClass⟩)

def injectExternal (vector : Bits 8) : Sem Unit := do
  if !(← regs).notifiedBy (.external vector) then Delivery.run (.external vector) else do
    persist fun r => { r with interruptShadow := .none }
    UserDelivery.process (if g.vmcs.inState .halted then some .halted else none)

def injectNmi : Sem Unit := do
  let virtual := g.vmcs.has .virtualNmis
  let blocks := virtual || (← showsIf .injectedNmiBlocks !(virtual || (← regs).cr4.fred))
  Delivery.run (if blocks then .nmi 0#16 else .injected ⟨.nmi, VectorOf.nmi, none, .benign⟩)

/-- IOPL is not checked. -/
def injectInt (vector : Bits 8) (next : Bits 64) : Sem Unit := do
  notifyHost (.delivering (.software .interrupt vector) next)
  modifyRegs fun s => { s with rip := next, interruptShadow := .none }
  watchingAccesses .debugTrapsInexact do
    if !(← Vme.takes vector) then Delivery.enter (.software .interrupt vector) else do
      Vme.deliver vector
      clearResumeFlag

def inject : Sem Unit := do
  let event := g.vmcs.injected
  let vector := event.vector
  let r ← regs
  let next := r.addressWidth.wrap (r.rip + g.vmcs.get injectedLength)
  let extra : InjectedData := ⟨g.vmcs.get injectedData, event.nestedException⟩
  persistGuest { g with injecting := false }
  { g with injecting := false }.mayDropNoted
  persistVirt fun v => { v with injected := some extra }
  match event.kind with
  | .external => g.injectExternal vector
