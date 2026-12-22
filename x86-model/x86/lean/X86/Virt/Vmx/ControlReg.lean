




















      g.apic.write VirtualApic.icrHigh (d.slice 40 8 ++ 0#24)
      g.apic.write VirtualApic.icrLow low
      g.sendToOther false low (d.field 32 32)
      g.sendToOther false low (d.field 40 8)
      storePhysical (g.apic + VirtualApic.icrLow) (d.slice 32 32 ++ low)
    else do
    exitWith VmxExit.controlReg (← x)
    g.virtualizeTpr
    if g.vmcs.has .apicAccesses then do
    pure ⟨Bits.zext 64 (v ++ 0x70#16), some (← linearPart a 0 2 .read), [], []⟩
    storePhysical g.vmcs.virtualTpr (Bits.zext bits (v <<< 4))
  (List.range (g.vmcs.get cr3TargetCount).toNat).map fun k => g.vmcs.get (cr3Targets + 2 * k)
  checkFixed g.vmcs.checkedInCr0 merged cr
  else do pure (g.seen cr (cr.read (← regs)))
  g.updateApic do
  g.updateApic do
  gpIf (v >>> 4 != 0#64)
  if g.shadowsTpr cr then do pure (Bits.zext 64 (← loadPhysical 8 g.vmcs.virtualTpr) >>> 4)
  if g.shadowsTpr cr then g.writeTpr v else do cr.write (← g.allowedValue cr v)
  let bits := if ← shows .virtualTprNarrow then 32 else 64
  let low := Bits.zext 32 d.notificationVector
  let merged := selectBits (g.guestHostMask cr) (cr.read (← regs)) v
  let shown := Cr0.ofBits (g.readShadow .cr0)
  let v ← g.allowedValue .cr0 (f (← regs).cr0).toBits
  modifyRegs fun r => { r with cr0 := .ofBits v }
  pure merged
  selectBits (g.guestHostMask cr) (g.readShadow cr) real
  unlessShown .cr8WriteKeepsBuffer serialize
  when (((f shown).toBits ^^^ shown.toBits) &&& g.guestHostMask .cr0 != 0#64) do
  when (g.readExits cr) (exitWith VmxExit.controlReg x)
  when (g.writeExits v cr) (exitWith VmxExit.controlReg x)
  | .cr0 => do gpIf (!(← cpu).vmx.cr0.admits cr0Bits v)
  | .cr0 => g.vmcs.get cr0Mask
  | .cr0 => g.vmcs.get cr0Shadow
  | .cr0 | .cr2 | .cr4 => false
  | .cr2 | .cr3 | .cr8 => 0#64
  | .cr2 | .cr3 | .cr8 => 0#64
  | .cr2 | .cr3 | .cr8 => pure ()
  | .cr3 => g.vmcs.has .cr3LoadExiting && !g.cr3TargetValues.contains v
  | .cr3 => g.vmcs.has .cr3StoreExiting
  | .cr4 => do gpIf (!(← cpu).vmx.cr4.admits everyBit v)
  | .cr4 => g.vmcs.get cr4Mask
  | .cr4 => g.vmcs.get cr4Shadow
  | .cr8 => g.vmcs.has .cr8LoadExiting
  | .cr8 => g.vmcs.has .cr8StoreExiting
  | .mem a => do
  | .reg _ => pure (.value (Bits.zext 64 (v ++ 0x30#16)))
  | cr => g.seen cr v != v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Control registers in a guest. The host owns some bits of CR0 and CR4, and CR8 may live in
/-- CLTS and LMSW exit if they would change what the host shows. -/
/-- SDM 3C 26.8. -/
/-- The notification of SENDUIPI goes through the virtual APIC. SDM 3C 32.7. -/
/-- The value with the host's bits kept. -/
/-- What the guest reads in the bits that the host owns. -/
@[expose] public section
def allowedValue (cr : ControlReg) (v : Bits 64) : Sem (Bits 64) := do
def changeCr0 (x : Sem ExitReport) (f : Cr0 → Cr0) : Sem Unit := do
def checkFixed (cr0Bits v : Bits 64) : ControlReg → Sem Unit
def cr3TargetValues : List (Bits 64) :=
def guestHostMask : ControlReg → Bits 64
def lmswReport (v : Bits 16) : RegMem .b16 → Sem ExitReport
def notifyVirtually (d : Upid) : Sem Unit :=
def readCr (x : ExitReport) (cr : ControlReg) : Sem (Bits 64) := do
def readExits : ControlReg → Bool
def readShadow : ControlReg → Bits 64
def seen (cr : ControlReg) (real : Bits 64) : Bits 64 :=
def shadowsTpr (cr : ControlReg) : Bool := cr.number == 8 && g.vmcs.has .tprShadow
def updateApic (m : Sem VmxGuest) : Sem Unit := do setGuest (← g.changingApic m)
def writeCr (x : ExitReport) (cr : ControlReg) (v : Bits 64) : Sem Unit := do
def writeExits (v : Bits 64) : ControlReg → Bool
def writeTpr (v : Bits 64) : Sem Unit := do
end VmxGuest
end X86
memory. SDM 3C 28.1.3, 28.3, 32.1.2, 32.3 and 32.7. -/
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs
public import X86.Virt.Vmx.Report
variable (g : VmxGuest)
