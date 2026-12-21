-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.ControlReg

/-! MSRs and the time-stamp counter in a guest. SDM 3C 27.6.9, 28.1.3 and 28.3, APX 6.49 and
6.69. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs VirtualApic

namespace VmxGuest
variable (g : VmxGuest)

def tsc (host : Bits 64) : Bits 64 :=
  let scaled := (Bits.zext 128 host * Bits.zext 128 (g.vmcs.get tscMultiplier)).slice 48 64
  if !g.vmcs.has .tscOffsetting then host
  else (if g.vmcs.has .tscScaling then scaled else host) + g.vmcs.get tscOffset

def tscMsr : Sem (Bits 64) := do
  let tsc ← TscMsr.tsc.read
  if ← showsIf .tscMsrUnscaled (g.vmcs.has .rdtscExiting && g.vmcs.has .tscOffsetting) then
    anyOf tsc [tsc + g.vmcs.get tscOffset]
  else pure (g.tsc tsc)

/-- The register of the virtual APIC behind an MSR. SDM 3C 32.5. -/
def apicOffset (index : Bits 32) : Option Nat :=
  if g.vmcs.has .x2apicMode && ApicMsr.inRange index then some (ofMsr index) else none

/-- The bits that a write may set, and its effect. -/
def apicWrites (v : Bits 64) : List (Nat × Bits 64 × Sem VmxGuest) :=
  let toSelf := if v.field 4 4 == 0 then pure (g.owing VmxExit.apicWrite selfIpi)
    else g.virtualizeSelfIpi (v.slice 0 8)
  let toOther := g.sendToOther false (v.slice 0 32) (v.field 32 32)
  (tpr, 0xFF#64, g.virtualizeTpr) ::
    (if g.delivers then [(eoi, 0#64, g.virtualizeEoi), (selfIpi, 0xFF#64, toSelf)] else []) ++
    if g.vmcs.has .ipiVirtualization then [(icrLow, ApicMsr.icrBits, toOther)] else []

def readOwnMsr (index : Bits 32) : Sem (Bits 64) :=
  if index == TscMsr.tsc.index then g.tscMsr
  else if g.vmcs.shadowsMsr index then pure (g.vmcs.get specCtrlShadow)
  else (Msr.ofIndex index).read

/-- Under interrupt delivery, a read of the virtual PPR gives `priority`, usually without the four
bytes above it. -/
def readMsr (index : Bits 32) : Sem (Bits 64) :=
  match (g.apicOffset index).filter fun x => x == tpr || g.vmcs.has .apicRegisters with
  | some offset => do
    checkLeases
    let x ← loadPhysical 64 (g.apic + offset)
    let level := Bits.zext 64 g.priority
    if offset != ppr || !g.delivers then pure x
    else do return if ← shows .virtualPprInPage then x &&& high32 ||| level else level
  | none => g.readOwnMsr index

def writeOwnMsr (index : Bits 32) (v : Bits 64) : Sem Unit := do
  let msr := Msr.ofIndex index
  checkTracing index
  if g.vmcs.shadowsMsr index then do
    msr.write (selectBits (g.vmcs.get specCtrlMask) (← msr.read) v)
    g.setField specCtrlShadow v
  else when (index.toNat != IntelMsr.biosUpdateTrigger) (keepingTimer (msr.write v))
