
























      storePhysical (g.apic + x.1) v
      x.2.2
    (if g.delivers then [(eoi, 0#64, g.virtualizeEoi), (selfIpi, 0xFF#64, toSelf)] else []) ++
    anyOf tsc [tsc + g.vmcs.get tscOffset]
    checkLeases
    else do return if ← shows .virtualPprInPage then x &&& high32 ||| level else level
    else g.virtualizeSelfIpi (v.slice 0 8)
    g.setField specCtrlShadow v
    g.updateApic do
    gpIf (!Bits.subsetOf v x.2.1)
    if g.vmcs.has .ipiVirtualization then [(icrLow, ApicMsr.icrBits, toOther)] else []
    if offset != ppr || !g.delivers then pure x
    let level := Bits.zext 64 g.priority
    let x ← loadPhysical 64 (g.apic + offset)
    msr.write (selectBits (g.vmcs.get specCtrlMask) (← msr.read) v)
  (ExitReport.value (Bits.zext 64 index)).adding (OperandInfo.register .reg1 data)
  (tpr, 0xFF#64, g.virtualizeTpr) ::
  (← g.latest).writeMsr index v
  checkTracing index
  else (if g.vmcs.has .tscScaling then scaled else host) + g.vmcs.get tscOffset
  else (Msr.ofIndex index).read
  else if g.vmcs.shadowsMsr index then pure (g.vmcs.get specCtrlShadow)
  else pure (g.tsc tsc)
  else when (index.toNat != IntelMsr.biosUpdateTrigger) (keepingTimer (msr.write v))
  g.exitOnWrite code x index
  g.exitOnWrite VmxExit.uwrmsr (namedMsr index src) index
  g.exitOnWrite VmxExit.wrmsrlist (← listReport index [(msrData, v)]) index
  g.readOrExit VmxExit.rdmsrlist (← listReport index []) index
  g.writeMsr index (← gpr src)
  g.writeMsr index v
  if !g.vmcs.has .tscOffsetting then host
  if g.vmcs.has .x2apicMode && ApicMsr.inRange index then some (ofMsr index) else none
  if g.vmcs.shadowsMsr index then do
  if index == TscMsr.tsc.index then g.tscMsr
  if ← g.msrExits 0 index then exitWith code x else g.readMsr index
  if ← showsIf .tscMsrUnscaled (g.vmcs.has .rdtscExiting && g.vmcs.has .tscOffsetting) then
  let index ← userMsr operand false
  let index ← userMsr operand true
  let msr := Msr.ofIndex index
  let scaled := (Bits.zext 128 host * Bits.zext 128 (g.vmcs.get tscMultiplier)).slice 48 64
  let toOther := g.sendToOther false (v.slice 0 32) (v.field 32 32)
  let toSelf := if v.field 4 4 == 0 then pure (g.owing VmxExit.apicWrite selfIpi)
  let tsc ← TscMsr.tsc.read
  match (g.apicOffset index).filter fun x => x == tpr || g.vmcs.has .apicRegisters with
  match (g.apicWrites v).find? (some ·.1 == g.apicOffset index) with
  match (msrPlace [0, 0xC0000000] index).filter fun _ => g.vmcs.has .useMsrBitmaps with
  match (← regs).virt.mode with
  pure ⟨Bits.zext 64 index, none, [], (instructionLength, ← anyWithin (bitsBelow 32)) :: details⟩
  requireUserWritable index
  setGpr dst (← g.readOrExit VmxExit.urdmsr (namedMsr index dst) index)
  stuckUnless (← g.latest).trapExit.isNone
  when (!g.vmcs.has .useMsrBitmaps) do exitWith code (← listReport 0#32 [])
  when (← g.msrExits 0x4000 index) (exitWith code x)
  | .vmxGuest x => pure x
  | _ => pure g
  | none => g.readOwnMsr index
  | none => g.writeOwnMsr index v
  | none => pure true
  | some k => mapBit (g.vmcs.get msrBitmaps) (first + k)
  | some offset => do
  | some x => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! MSRs and the time-stamp counter in a guest. SDM 3C 27.6.9, 28.1.3 and 28.3, APX 6.49 and
/-- A write to the virtual APIC that exits afterwards is not modelled. -/
/-- The bits for reads come first, then those for writes. -/
/-- The bits that a write may set, and its effect. -/
/-- The guest as the earlier items of an MSR list left it. -/
/-- The length of these instructions is not promised. -/
/-- The register of the virtual APIC behind an MSR. SDM 3C 32.5. -/
/-- Under interrupt delivery, a read of the virtual PPR gives `priority`, usually without the four
6.69. -/
@[expose] public section
bytes above it. -/
def apicOffset (index : Bits 32) : Option Nat :=
def apicWrites (v : Bits 64) : List (Nat × Bits 64 × Sem VmxGuest) :=
def exitOnWrite (code : Nat) (x : ExitReport) (index : Bits 32) : Sem Unit := do
def latest : Sem VmxGuest := do
def listReport (index : Bits 32) (details : VmcsFields) : Sem ExitReport := do
def msrExits (first : Nat) (index : Bits 32) : Sem Bool :=
def namedMsr (index : Bits 32) (data : Gpr) : ExitReport :=
def readListed (index : Bits 32) : Sem (Bits 64) := do
def readMsr (index : Bits 32) : Sem (Bits 64) :=
def readOrExit (code : Nat) (x : ExitReport) (index : Bits 32) : Sem (Bits 64) := do
def readOwnMsr (index : Bits 32) : Sem (Bits 64) :=
def readUserMsr (dst : Gpr) (operand : RegImm .b64) : Sem Unit := do
def requireBitmaps (code : Nat) : Sem Unit :=
def tsc (host : Bits 64) : Bits 64 :=
def tscMsr : Sem (Bits 64) := do
def writeListed (index : Bits 32) (v : Bits 64) : Sem Unit := do
def writeMsr (index : Bits 32) (v : Bits 64) : Sem Unit :=
def writeOrExit (code : Nat) (x : ExitReport) (index : Bits 32) (v : Bits 64) : Sem Unit := do
def writeOwnMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
def writeUserMsr (operand : RegImm .b64) (src : Gpr) : Sem Unit := do
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs VirtualApic
public import X86.Virt.Vmx.ControlReg
variable (g : VmxGuest)
