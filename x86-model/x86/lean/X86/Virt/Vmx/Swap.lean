-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Format

/-! Registers that a VMCS holds only with a control, and lists of MSRs in memory.
SDM 3C 29.3.2, 29.4, 30.3.1, 30.4, 30.5.1 and 30.6. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs

/-- Bit 48 is for metrics. -/
def counterEnables (c : CpuModel) : Sem (Bits 64 × Bits 64) := do
  let sure := (IntelMsr.counterBits c).setBit 48 (← PlatformMsr.hasMetrics)
  pure (sure, if c.hidesCounters then bitsBelow 49 else sure)

/-- Leaf 1CH lists the filters by privilege, by kind of branch and for calls. SDM 1 21.3,
3B 21.1.2. -/
def branchFilterBits (c : CpuModel) : Bits 64 × Bits 64 :=
  let filters := [(0, [1, 2]), (1, List.range' 16 7), (2, [3])]
  let sure := bitsAt (0 :: (filters.filter fun x => (c.cpuid 0x1C 0).ebx.bit x.1).flatMap (·.2))
  (sure, if c.has .hypervisor then 0x7F000F#64 else sure)

/-- Bits that are accepted wherever they are defined, and the bits that may be defined.
SDM 3C Table 36-6, 4 Table 2-2. -/
def loadableBits (c : CpuModel) : Sem (List (Nat × Bits 64 × Bits 64)) := do
  pure
    [(IntelMsr.perfGlobalCtrl, ← counterEnables c),
     (IntelMsr.bndcfgs, everyBit, ~~~0xFFC#64),
     (IntelMsr.rtitCtl, bitsAt [0, 2, 3, 10, 11, 13], 0x180FFFF8F7BFFFF#64),
     (IntelMsr.lbrCtl, branchFilterBits c)]

def keptInMsr (c : CpuModel) (index : Nat) (v : Bits 64) : Bits 64 :=
  if index == IntelMsr.bndcfgs then c.signExtend v else v

/-- The `defined` bits of the value last written, unless hardware cleared them; it keeps
PERF_GLOBAL_CTRL from counter version 4 on, but for bit 3 where transactions may use counter 3.
Writes to RTIT_CTL and LBR_CTL, and those of XRSTORS, are not tracked. SDM 3B 20.4.7. -/
def lastWritten (index : Nat) (defined : Bits 64) : Sem (Bits 64) := do
  let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
  let tracked := ![IntelMsr.rtitCtl, IntelMsr.lbrCtl].contains index
  let v ← orAny ((← PlatformMsr.held (Bits.ofNat 32 index)).filter fun _ => tracked)
  let c ← cpu
  let kept := keptInMsr c index (v &&& defined &&& ~~~rule.unmodelled)
  let stays := index == IntelMsr.perfGlobalCtrl && 3 <ᵇ c.counterVersion
  let shared := if c.lacksMsr (Bits.ofNat 32 IntelMsr.tsxForceAbort) then 0#64 else bitsAt [3]
  if stays then disturb shared kept else anyOf 0#64 [kept]

inductive VmcsRegister
  | dr7 | debugCtl | pat | efer | pkrs | ssp | uinv
  | cet (reg : CetMsr)
  | fred (reg : FredMsr)
  | platform (index : Nat)

namespace VmcsRegister

def read : VmcsRegister → Sem (Bits 64)
  | dr7 => do pure (← regs).debug.dr7.toBits
  | debugCtl => do DebugMsr.debugCtl.read (← regs).debug
  | pat => do pure (← regs).pat
  | efer => do pure (← regs).efer.toBits
  | pkrs => do return Bits.zext 64 (← regs).pkrs
  | ssp => do pure (← regs).ssp
  | uinv => do return Bits.zext 64 (← regs).uintr.uinv
  | cet reg => do return reg.read (← regs).cet
  | fred reg => do return reg.read (← regs).fred
  | platform index => do
    match (← loadableBits (← cpu)).lookup index with
    | some bits => lastWritten index bits.2
    | none => do orAny (← PlatformMsr.setting index)

/-- Unlike WRMSR this never faults. NXE may be loaded though disabled (Intel erratum SKX56). -/
def write (v : Bits 64) : VmcsRegister → Sem Unit
  | dr7 => modifyRegs fun r => { r with debug.dr7 := .ofBits v }
  | debugCtl => do
    stuckUnless (v &&& (DebugMsr.debugCtlRule (← cpu)).unmodelled == 0#64)
    modifyRegs fun r => { r with debug.debugCtl := .ofBits v }
  | pat => modifyRegs fun r => { r with pat := v }
  | efer => do
    let dropped ← if (Efer.known v).nxe then MsrSwitch.noExecuteOff.applies else pure false
    modifyRegs fun r => { r with efer := .known v }
    when dropped (maybe (modifyRegs fun r => { r with efer.nxe := false }))
  | pkrs => modifyRegs fun r => { r with pkrs := Bits.zext 32 v }
  | ssp => modifyRegs fun r => { r with ssp := v }
  | uinv => setUintr fun u => { u with uinv := Bits.zext 8 v }
  | cet reg => modifyRegs fun r => { r with cet := reg.assign r.cet v }
  | fred reg => modifyRegs (setFred fun f => reg.assign v f)
  | platform index => do
    let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
    stuckUnless (v &&& rule.unmodelled == 0#64)
    askPlatform (.writeMsr (Bits.ofNat 32 index) (keptInMsr (← cpu) index v))

abbrev Places := List (Nat × VmcsRegister)

def fredIn (field : Nat → Nat) : Places :=
  [FredMsr.config, .rsp 1#2, .rsp 2#2, .rsp 3#2, .stklvls, .ssp1, .ssp2,
