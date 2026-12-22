





















    (Msr.ofIndex n).write (← gpr src)
    checkUmip
    checkUmip
    dst.write (← machineStatusWord)
    dst.writeSelector (← regs).ldtr.selector
    dst.writeSelector (← regs).tr.selector
    else do pure (c.listsIntelCounter kind (index.field 0 16) || (← listsMetrics index))
    else pure 0#n
    fence .lfence
    gpIf ((← readGpr .b32 .rcx) != 0#32 || (← readGpr .b32 .rdx) != 0#32)
    gpIf ((← readGpr .b32 .rcx) != 0#32)
    if ← quirk .failedRdrandUndefined then do pure ((← undefinedResult .failedRandom n) [])
    let beyond := c.reports .rdpru && Bits.ult (c.addressLeaf.edx >>> 16) (← readGpr .b32 .rcx)
    let c ← cpu
    let draw ← askPlatform .random
    let n ← userMsr index true
    let r ← regs
    let v ← readGpr .b32 .rax
    let x ← cpuidLeaf (← readGpr .b32 .rax).toNat (← readGpr .b32 .rcx).toNat
    mayGpIf (!e.isNestedPageFault)
    modifyRegs fun r => { r with pkru := v }
    pure (r.cr0.toBits.splice 16 (← anyBits 16))
    raise e
    readTsc
    readTsc
    requirePmc
    requireSmsw
    requireTsc
    requireTsc
    requireUserWritable n
    selectorVisible
    selectorVisible
    serialize
    setOnlyFlag .cf draw.isSome
    ud
    udIf (!(← regs).cr4.pke)
    udIf (!(← regs).cr4.pke)
    udIf (r.cr4.tsd && r.cpl != ring0)
    unlessShown .wrpkruKeepsBuffer (fence .drain)
    when ((← regs).cpl != ring0) do gpIf (← MsrSwitch.anyApplies MsrSwitch.kernelOnlyCpuid)
    whenShown .rdpruSetsFlags do setOnlyFlag .cf (← anyBool)
    whenShown .rsmChecksLevel requireCpl0
    writeEdxEax (Bits.zext 64 (← regs).pkru)
    writeEdxEax (← if beyond then pure 0#64 else anyBits 64)
    writeEdxEax (← readCounter (← readGpr .b32 .rcx))
    writeGpr .b32 .rax x.eax
    writeGpr .b32 .rbx x.ebx
    writeGpr .b32 .rcx (← regs).tscAux
    writeGpr .b32 .rcx x.ecx
    writeGpr .b32 .rdx x.edx
    writeGpr size.size dst (← op.result size.bits draw)
    writeTableRegister a (← regs).gdtr
    writeTableRegister a (← regs).idtr
  checkCounter index
  checkUmip
  else (IntelMsr.counterRule c kind).observe none
  else i <ᵇ 12 + min 16 ((c.cpuid 0x80000022 0).ebx.field 10 6)
  else if i <ᵇ 16 then c.has (if i <ᵇ 10 then .northbridgeCounters else .cacheCounters)
  else pure r.cr0.toBits
  gpIf (!(← load 8 loc).bit (index.field 0 3))
  gpIf (index >>> 14 != 0#64)
  gpIf (index.toNat != IntelMsr.uarchMiscCtl)
  grantedMsr (← userMsrIndex index) writes
  if (← cpu).has .hypervisor then maybe checkUmip else checkUmip
  if c.hasQuirk .amdRegisters || !c.listsIntelCounter kind (index.field 0 16) then anyBits 64
  if c.hidesCounters || mayExist then mayGpIf (!listed) else gpIf (!listed)
  if i <ᵇ 6 then i <ᵇ 4 || c.has .perfctrCore
  if index != 0x20000000#32 || (← regs).inUserMode then pure false else PlatformMsr.hasMetrics
  if ← showsIf .smswFreesUpperHalf (!r.in64BitMode) then do
  index.read
  let amd := c.hasQuirk .amdRegisters
  let c ← cpu
  let c ← cpu
  let clock := (← cpu).has .hypervisor && (← readGpr .b32 .rcx) >>> 2 == 0x4000#32
  let kind := index.field 16 16
  let kind := index.field 16 16
  let la := (r.userMsrCtl &&& ~~~1#64) + (index.setBit 14 writes >>> 3)
  let listed ← if amd then pure (c.asReported.hasAmdCounter index.toNat && !c.has .hypervisor)
  let loc ← onFault (locateLinear r la 1 ⟨.read, .implicit, .b64⟩ gp) fun e => do
  let mayExist := if amd then c.hasAmdCounter index.toNat else kind == 0x2000
  let r ← regs
  let r ← regs
  pure (Bits.zext 32 index)
  storeInTwo false a t.limit (Bits.zext (← regs).addressWidth.size.bits t.base)
  udIf (!(← regs).userMsrsEnabled)
  udIn8086Mode
  when (!(← regs).cr4.pce) (if clock then maybe requireCpl0 else requireCpl0)
  | .cpuid => do
  | .ptwrite _ src => void src.read
  | .random op size dst => do  -- RDRAND RDSEED
  | .rdpid dst => do writeGpr .b32 dst (← regs).tscAux
  | .rdpkru => do
  | .rdpmc => do
  | .rdpru => do
  | .rdrand, none => do
  | .rdseed, none => pure 0#n
  | .rdtsc => do
  | .rdtscp => do
  | .rsm => do
  | .sgdt _ a => do
  | .sidt _ a => do
  | .sldt dst => do
  | .smsw dst => do
  | .str dst => do
  | .urdmsr dst index => do setGpr dst (← (Msr.ofIndex (← userMsr index false)).read)
  | .uwrmsr index src => do
  | .wrpkru => do
  | _, some v => pure (Bits.zext n v)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! System instructions that user code may be allowed to run, and RSM. No modelled state has tracing
/-- A hypervisor that emulates UMIP cannot stop SMSW. -/
/-- CPUID does not list Intel's metrics, kind 2000H, or say which of AMD's counters are hidden or
/-- CR4.UMIP hides system registers from user code. -/
/-- For user code the MSR that lists Intel's metrics is not consulted. -/
/-- Six core counters, four northbridge, six cache, then the other northbridge ones. APM 3 RDPMC. -/
/-- The bitmap has one bit for reading each of the first 4000H registers, then one for writing.
/-- The checks of SLDT and STR. -/
/-- VMware may show user code its clocks as counters from 10000H. -/
@[expose] public section
A fault on the bitmap may become #GP, since the register may be checked first. -/
abbrev requireSmsw : Sem Unit := do
def checkCounter (index : Bits 32) : Sem Unit := do
def checkUmip : Sem Unit := do when (← regs).cr4.umip requireCpl0
def CpuModel.hasAmdCounter (c : CpuModel) (i : Nat) : Bool :=
def grantedMsr (index : Bits 64) (writes : Bool) : Sem (Bits 32) := do
def listsMetrics (index : Bits 32) : Sem Bool := do
def machineStatusWord : Sem (Bits 64) := do
def RandomOp.result (n : Nat) : RandomOp → Option (Bits 64) → Sem (Bits n)
def readCounter (index : Bits 32) : Sem (Bits 64) := do
def readTsc : Sem Unit := do writeEdxEax (← TscMsr.tsc.read)
def requirePmc : Sem Unit := do
def requireUserWritable (index : Bits 32) : Sem Unit :=
def selectorVisible : Sem Unit := do
def SystemInstr.run : SystemInstr → Sem Unit
def userMsr (index : RegImm .b64) (writes : Bool) : Sem (Bits 32) := do
def userMsrIndex (index : RegImm .b64) : Sem (Bits 64) := do
def writeTableRegister (a : Address) (t : TableRegister) : Sem Unit := do
end Insn
end X86
module
namespace Insn
namespace X86
open Sem
or system management mode. -/
public import X86.Insn.General.SegmentInstr
public import X86.Insn.System.Cpuid
public import X86.Msr.Msr
public import X86.Syntax.System
withheld by a hypervisor. -/
