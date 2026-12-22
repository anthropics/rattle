



































     (IntelMsr.bndcfgs, everyBit, ~~~0xFFC#64),
     (IntelMsr.lbrCtl, branchFilterBits c)]
     (IntelMsr.rtitCtl, bitsAt [0, 2, 3, 10, 11, 13], 0x180FFFF8F7BFFFF#64),
    [(IntelMsr.perfGlobalCtrl, ← counterEnables c),
    askPlatform (.writeMsr (Bits.ofNat 32 index) (keptInMsr (← cpu) index v))
    let dropped ← if (Efer.known v).nxe then MsrSwitch.noExecuteOff.applies else pure false
    let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
    match (← loadableBits (← cpu)).lookup index with
    modifyRegs fun r => { r with debug.debugCtl := .ofBits v }
    modifyRegs fun r => { r with efer := .known v }
    stuckUnless (v &&& (DebugMsr.debugCtlRule (← cpu)).unmodelled == 0#64)
    stuckUnless (v &&& rule.unmodelled == 0#64)
    when dropped (maybe (modifyRegs fun r => { r with efer.nxe := false }))
    | none => do orAny (← PlatformMsr.setting index)
    | some bits => lastWritten index bits.2
   (.clearUinv, [uinv])]
   (.loadGuestCet, cetFrom guestCet), (.loadGuestPkrs, [(guestPkrs, pkrs)]),
   (.loadGuestEfer, [(guestEfer, efer)]), (.loadGuestFred, fredIn guestFred)] ++ alwaysSaved
   (.loadGuestSpecCtrl, [(guestSpecCtrl, speculation)])]
   (.loadHostEfer, [(hostEfer, efer)]), (.loadHostCet, cetFrom hostCet),
   (.loadHostPkrs, [(hostPkrs, pkrs)]), (.loadHostFred, fredIn hostFred),
   (.loadHostSpecCtrl, [(hostSpecCtrl, speculation)])]
   (.loadLbrCtl, [(guestLbrCtl, branches)]), (.loadUinv, [(guestUinv, uinv)]),
   (.savePat, [(guestPat, pat)]), (.saveEfer, [(guestEfer, efer)]), (.saveFred, fredIn guestFred)]
   .ssp3].zipIdx.map fun x => (field x.2, fred x.1)
  (rows.filter (v.has ·.1)).flatMap (·.2)
  (sure, if c.has .hypervisor then 0x7F000F#64 else sure)
  (v.get exitReason).field 0 16 == VmxExit.instructionTimeout && (v.get exitQualification).bit 0
  [(.clearBndcfgs, [bounds]), (.clearRtitCtl, [trace]), (.clearLbrCtl, [branches]),
  [(.loadBndcfgs, [(guestBndcfgs, bounds)]), (.loadRtitCtl, [(guestRtitCtl, trace)]),
  [(.loadGuestPerf, [(guestPerfControl, perf)]), (.loadGuestPat, [(guestPat, pat)]),
  [(.loadHostPerf, [(hostPerfControl, perf)]), (.loadHostPat, [(hostPat, pat)]),
  [(.saveDebug, debugControls), (.savePerf, [(guestPerfControl, perf)]),
  [(field, cet .sCet), (field + 2, ssp), (field + 4, cet .isstAddr)]
  [FredMsr.config, .rsp 1#2, .rsp 2#2, .rsp 3#2, .stklvls, .ssp1, .ssp2,
  checkTracing index
  gpIf (index >>> 32 != 0#64 || index >>> 8 == 8#64 || refused.contains index.toNat)
  gpIf (index.toNat == IntelMsr.rtitCtl && !(← cpu).vmx.tracesInVmx)
  gpIf (← showsIf .listsRefusePastApic (index >>> 11 == 1#64))
  if index == IntelMsr.bndcfgs then c.signExtend v else v
  if stays then disturb shared kept else anyOf 0#64 [kept]
  let c ← cpu
  let filters := [(0, [1, 2]), (1, List.range' 16 7), (2, [3])]
  let index ← listedMsr [IntelMsr.smbase] a
  let index ← listedMsr [IntelMsr.smmMonitorCtl, 0xC0000100, 0xC0000101] a
  let index ← loadPhysical 64 a
  let kept := keptInMsr c index (v &&& defined &&& ~~~rule.unmodelled)
  let msr := Msr.ofIndex index
  let n := (v.get count).toNat
  let rule ← orStuck (← PlatformMsr.described (Bits.ofNat 32 index))
  let seen ← (Msr.ofIndex index).read
  let shared := if c.lacksMsr (Bits.ofNat 32 IntelMsr.tsxForceAbort) then 0#64 else bitsAt [3]
  let stays := index == IntelMsr.perfGlobalCtrl && 3 <ᵇ c.counterVersion
  let sure := (IntelMsr.counterBits c).setBit 48 (← PlatformMsr.hasMetrics)
  let sure := bitsAt (0 :: (filters.filter fun x => (c.cpuid 0x1C 0).ebx.bit x.1).flatMap (·.2))
  let tracked := ![IntelMsr.rtitCtl, IntelMsr.lbrCtl].contains index
  let v ← orAny ((← PlatformMsr.held (Bits.ofNat 32 index)).filter fun _ => tracked)
  let x ← if index.toNat == IntelMsr.perfGlobalCtrl then VmcsRegister.perf.read else pure seen
  mayGpIf ([IntelMsr.biosUpdateTrigger, IntelMsr.biosSignId].contains index.toNat)
  msr.write (← loadPhysical 64 (a + 8))
  pure
  pure ((List.range n).map ((v.get area).toNat + 16 * ·))
  pure (Bits.zext 32 index)
  pure (sure, if c.hidesCounters then bitsBelow 49 else sure)
  pure index
  storePhysical (a + 8) (← if v.shadowsMsr index then anyBits 64 else pure x)
  stuckIf (← showsIf .missingListedMsrFatal !msr.spec.implemented (← cpu).asReported)
  stuckUnless (n ≤ᵇ (← cpu).vmx.msrListLimit)
  when (v.shadowsMsr (← loadMsr a)) do VmcsRegister.speculation.write (← anyBits 64)
  | cet (reg : CetMsr)
  | cet reg => do return reg.read (← regs).cet
  | cet reg => modifyRegs fun r => { r with cet := reg.assign r.cet v }
  | debugCtl => do
  | debugCtl => do DebugMsr.debugCtl.read (← regs).debug
  | dr7 => do pure (← regs).debug.dr7.toBits
  | dr7 => modifyRegs fun r => { r with debug.dr7 := .ofBits v }
  | dr7 | debugCtl | pat | efer | pkrs | ssp | uinv
  | efer => do
  | efer => do pure (← regs).efer.toBits
  | fred (reg : FredMsr)
  | fred reg => do return reg.read (← regs).fred
  | fred reg => modifyRegs (setFred fun f => reg.assign v f)
  | pat => do pure (← regs).pat
  | pat => modifyRegs fun r => { r with pat := v }
  | pkrs => do return Bits.zext 64 (← regs).pkrs
  | pkrs => modifyRegs fun r => { r with pkrs := Bits.zext 32 v }
  | platform (index : Nat)
  | platform index => do
  | platform index => do
  | ssp => do pure (← regs).ssp
  | ssp => modifyRegs fun r => { r with ssp := v }
  | uinv => do return Bits.zext 64 (← regs).uintr.uinv
  | uinv => setUintr fun u => { u with uinv := Bits.zext 8 v }
  ⟨.ofBits ((v.get cs).slice 0 16), v.get rsp, v.get rip, (v.get cs).slice 16 16⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Registers that a VMCS holds only with a control, and lists of MSRs in memory.
/-- An exit saves these wherever their fields exist. -/
/-- Bit 48 is for metrics. -/
/-- Bits that are accepted wherever they are defined, and the bits that may be defined.
/-- Leaf 1CH lists the filters by privilege, by kind of branch and for calls. SDM 1 21.3,
/-- Loaded at entry, and not reset by every exit. -/
/-- SDM 3C 26.8. -/
/-- The `defined` bits of the value last written, unless hardware cleared them; it keeps
/-- The addresses of the 16-byte entries. A list longer than advised has no defined effect.
/-- The last exit said that the guest should not be resumed. SDM 3C 30.2.1. -/
/-- The microcode registers may be refused. SDM 4 Table 2-2. -/
/-- Unlike WRMSR this never faults. NXE may be loaded though disabled (Intel erratum SKX56). -/
3B 21.1.2. -/
@[expose] public section
abbrev Places := List (Nat × VmcsRegister)
def alwaysSaved : List (VmxControl × Places) :=
def bounds : VmcsRegister := platform IntelMsr.bndcfgs
def branches : VmcsRegister := platform IntelMsr.lbrCtl
def branchFilterBits (c : CpuModel) : Bits 64 × Bits 64 :=
def cetFrom (field : Nat) : Places :=
def checkTracing (index : Bits 32) : Sem Unit := do
def clearedAtExit : List (VmxControl × List VmcsRegister) :=
def counterEnables (c : CpuModel) : Sem (Bits 64 × Bits 64) := do
def debugControls : Places := [(guestDr7, dr7), (guestDebugCtl, debugCtl)]
def fredIn (field : Nat → Nat) : Places :=
def keptInMsr (c : CpuModel) (index : Nat) (v : Bits 64) : Bits 64 :=
def lastWritten (index : Nat) (defined : Bits 64) : Sem (Bits 64) := do
def listedMsr (refused : List Nat) (a : PAddr) : Sem (Bits 32) := do
def loadableBits (c : CpuModel) : Sem (List (Nat × Bits 64 × Bits 64)) := do
def loadedAtEntry : List (VmxControl × Places) := (.loadDebug, debugControls) :: outlastingEntry
def loadedAtExit : List (VmxControl × Places) :=
def loadGuestMsr (a : PAddr) : Sem Unit := do
def loadMsr (a : PAddr) : Sem (Bits 32) := do
def loadPlace (x : Nat × VmcsRegister) : Sem Unit := x.2.write (v.get x.1)
def lostGuest : Bool :=
def msrEntries (area count : Nat) : Sem (List PAddr) := do
def outlastingEntry : List (VmxControl × Places) :=
def perf : VmcsRegister := platform IntelMsr.perfGlobalCtrl
def read : VmcsRegister → Sem (Bits 64)
def savedAtExit : List (VmxControl × Places) :=
def select {α : Type} (rows : List (VmxControl × List α)) : List α :=
def shadowsMsr (index : Bits 32) : Bool := v.has .virtualSpecCtrl && index.toNat == specCtrl
def speculation : VmcsRegister := platform specCtrl
def storeMsr (a : PAddr) : Sem Unit := do
def sysenter (cs rsp rip : Nat) : Sysenter :=
def trace : VmcsRegister := platform IntelMsr.rtitCtl
def write (v : Bits 64) : VmcsRegister → Sem Unit
end Vmcs
end VmcsRegister
end X86
inductive VmcsRegister
module
namespace Vmcs
namespace VmcsRegister
namespace X86
open Insn Sem Virt Vmcs
PERF_GLOBAL_CTRL from counter version 4 on, but for bit 3 where transactions may use counter 3.
public import X86.Virt.Vmx.Format
SDM 3C 29.3.2, 29.4, 30.3.1, 30.4, 30.5.1 and 30.6. -/
SDM 3C Table 36-6, 4 Table 2-2. -/
SDM 3D A.6. -/
variable (v : Vmcs)
Writes to RTIT_CTL and LBR_CTL, and those of XRSTORS, are not tracked. SDM 3B 20.4.7. -/
