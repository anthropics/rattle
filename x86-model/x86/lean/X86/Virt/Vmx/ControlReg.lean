-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Report

/-! Control registers in a guest. The host owns some bits of CR0 and CR4, and CR8 may live in
memory. SDM 3C 28.1.3, 28.3, 32.1.2, 32.3 and 32.7. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- SDM 3C 26.8. -/
def checkFixed (cr0Bits v : Bits 64) : ControlReg → Sem Unit
  | .cr0 => do gpIf (!(← cpu).vmx.cr0.admits cr0Bits v)
  | .cr4 => do gpIf (!(← cpu).vmx.cr4.admits everyBit v)
  | .cr2 | .cr3 | .cr8 => pure ()

namespace VmxGuest
variable (g : VmxGuest)

def guestHostMask : ControlReg → Bits 64
  | .cr0 => g.vmcs.get cr0Mask
  | .cr4 => g.vmcs.get cr4Mask
  | .cr2 | .cr3 | .cr8 => 0#64

/-- What the guest reads in the bits that the host owns. -/
def readShadow : ControlReg → Bits 64
  | .cr0 => g.vmcs.get cr0Shadow
  | .cr4 => g.vmcs.get cr4Shadow
  | .cr2 | .cr3 | .cr8 => 0#64

def seen (cr : ControlReg) (real : Bits 64) : Bits 64 :=
  selectBits (g.guestHostMask cr) (g.readShadow cr) real

def cr3TargetValues : List (Bits 64) :=
  (List.range (g.vmcs.get cr3TargetCount).toNat).map fun k => g.vmcs.get (cr3Targets + 2 * k)

def writeExits (v : Bits 64) : ControlReg → Bool
  | .cr3 => g.vmcs.has .cr3LoadExiting && !g.cr3TargetValues.contains v
  | .cr8 => g.vmcs.has .cr8LoadExiting
  | cr => g.seen cr v != v

def readExits : ControlReg → Bool
  | .cr3 => g.vmcs.has .cr3StoreExiting
  | .cr8 => g.vmcs.has .cr8StoreExiting
  | .cr0 | .cr2 | .cr4 => false

def shadowsTpr (cr : ControlReg) : Bool := cr.number == 8 && g.vmcs.has .tprShadow

def updateApic (m : Sem VmxGuest) : Sem Unit := do setGuest (← g.changingApic m)
