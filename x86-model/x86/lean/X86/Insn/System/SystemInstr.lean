-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.General.SegmentInstr
public import X86.Insn.System.Cpuid
public import X86.Syntax.System

/-! System instructions that user code may be allowed to run, and RSM. No modelled state has tracing
or system management mode. -/

@[expose] public section
namespace X86

/-- Six core counters, four northbridge, six cache, then the other northbridge ones. APM 3 RDPMC. -/
def CpuModel.hasAmdCounter (c : CpuModel) (i : Nat) : Bool :=
  if i <ᵇ 6 then i <ᵇ 4 || c.has .perfctrCore
  else if i <ᵇ 16 then c.has (if i <ᵇ 10 then .northbridgeCounters else .cacheCounters)
  else i <ᵇ 12 + min 16 ((c.cpuid 0x80000022 0).ebx.field 10 6)

namespace Insn
open Sem

def readTsc : Sem Unit := do writeEdxEax (← TscMsr.tsc.read)

/-- For user code the MSR that lists Intel's metrics is not consulted. -/
def listsMetrics (index : Bits 32) : Sem Bool := do
  if index != 0x20000000#32 || (← regs).inUserMode then pure false else PlatformMsr.hasMetrics

/-- CPUID does not list Intel's metrics, kind 2000H, or say which of AMD's counters are hidden or
withheld by a hypervisor. -/
def checkCounter (index : Bits 32) : Sem Unit := do
  let c ← cpu
  let amd := c.hasQuirk .amdRegisters
  let kind := index.field 16 16
  let listed ← if amd then pure (c.asReported.hasAmdCounter index.toNat && !c.has .hypervisor)
    else do pure (c.listsIntelCounter kind (index.field 0 16) || (← listsMetrics index))
  let mayExist := if amd then c.hasAmdCounter index.toNat else kind == 0x2000
  if c.hidesCounters || mayExist then mayGpIf (!listed) else gpIf (!listed)

def readCounter (index : Bits 32) : Sem (Bits 64) := do
  checkCounter index
  let c ← cpu
  let kind := index.field 16 16
  if c.hasQuirk .amdRegisters || !c.listsIntelCounter kind (index.field 0 16) then anyBits 64
  else (IntelMsr.counterRule c kind).observe none

def RandomOp.result (n : Nat) : RandomOp → Option (Bits 64) → Sem (Bits n)
  | _, some v => pure (Bits.zext n v)
  | .rdrand, none => do
    if ← quirk .failedRdrandUndefined then do pure ((← undefinedResult .failedRandom n) [])
    else pure 0#n
  | .rdseed, none => pure 0#n

/-- CR4.UMIP hides system registers from user code. -/
def checkUmip : Sem Unit := do when (← regs).cr4.umip requireCpl0

/-- The checks of SLDT and STR. -/
def selectorVisible : Sem Unit := do
  udIn8086Mode
  checkUmip

def machineStatusWord : Sem (Bits 64) := do
  let r ← regs
  if ← showsIf .smswFreesUpperHalf (!r.in64BitMode) then do
    pure (r.cr0.toBits.splice 16 (← anyBits 16))
  else pure r.cr0.toBits

def writeTableRegister (a : Address) (t : TableRegister) : Sem Unit := do
  storeInTwo false a t.limit (Bits.zext (← regs).addressWidth.size.bits t.base)

def userMsrIndex (index : RegImm .b64) : Sem (Bits 64) := do
  udIf (!(← regs).userMsrsEnabled)
  index.read

/-- The bitmap has one bit for reading each of the first 4000H registers, then one for writing.
A fault on the bitmap may become #GP, since the register may be checked first. -/
def grantedMsr (index : Bits 64) (writes : Bool) : Sem (Bits 32) := do
  gpIf (index >>> 14 != 0#64)
  let r ← regs
  let la := (r.userMsrCtl &&& ~~~1#64) + (index.setBit 14 writes >>> 3)
  let loc ← onFault (locateLinear r la 1 ⟨.read, .implicit, .b64⟩ gp) fun e => do
    mayGpIf (!e.isNestedPageFault)
    raise e
  gpIf (!(← load 8 loc).bit (index.field 0 3))
