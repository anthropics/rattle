


















    ask (.changeTlb .dropAll))
    changeControls fun r => { r with pat := v }
    gpIf (!validPat v)
    gpIf (v &&& high32 != 0#64)
    modifyRegs fun r => { r with pkrs := Bits.zext 32 v }
    when (c.hasQuirk .extendedEfer) (fence .drain)
   (18, .interruptibleWbinvd), (20, .upperAddressIgnore), (21, .automaticIbrs),
   (24, .enhancedTlbi)]
  (Efer.basic ||| c.bitsFor Efer.optional).setBit 13 lmsle
  [(0x277#32, pat), (0x6E1#32, pkrs), (0xC0000080#32, efer)].lookup index
  [(11, .nx), (12, .svm), (14, .fastFxsave), (15, .tce), (17, .mcommit),
  ask (.changeTlb .newControls)
  changeControls fun s => { s with efer := { x with lma := r.efer.lma } }
  gpIf (!Bits.subsetOf kept (Efer.implemented c))
  gpIf ((x.lme != r.efer.lme && r.cr0.pg) || (x.lma != r.efer.lma && c.hasQuirk .extendedEfer))
  let c ← cpu
  let kept ← dropUnused v Efer.unused
  let lmsle := c.hasQuirk .extendedEfer && !c.has .noLongModeLimits
  let r ← regs
  let x ← orStuck (Efer.ofBits kept)
  match reg with
  mayGpIf (!Bits.subsetOf kept (Efer.implemented c.asReported))
  persist change
  when (x.nxe != r.efer.nxe) (unlessShownBare .controlsKeepTlb do
  when (x.nxe && !r.efer.nxe) do gpIf (← MsrSwitch.noExecuteOff.applies)
  when x.svme do gpIf (← MsrSwitch.svmDisabled.applies)
  | .pkrs => pure ()
  | _ => serialize
  | _ => true
  | efer => r.efer.toBits
  | efer => setEfer v
  | pat => do
  | pat => r.pat
  | pkrs => Bits.zext 64 r.pkrs
  | pkrs => c.has .pks
  | pkrs => do
  ⟨(reg.implemented ·), fun r => pure (reg.read r), reg.write, false, reg.afterWrite⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that control paging and long mode. SDM 3A 2.2.1, 5.6.2 and 14.12, APM 2 3.1.7. -/
/-- Bits 1 to 7. -/
/-- Bits that exist only with a feature. -/
/-- LMA cannot be written (SDM 3A 5.1.1), and firmware can lock SVME (APM 2 15.4). On AMD the flush
/-- SCE, LME and LMA. -/
@[expose] public section
def afterWrite : PagingMsr → Sem Unit
def changeControls (change : Regs → Regs) : Sem Unit := do
def Efer.basic : Bits 64 := 0x501#64
def Efer.implemented (c : CpuModel) : Bits 64 :=
def Efer.optional : List (Nat × Feature) :=
def Efer.unused : Bits 64 := 0xFE#64
def implemented (c : CpuModel) : PagingMsr → Bool
def ofIndex (index : Bits 32) : Option PagingMsr :=
def read (r : Regs) : PagingMsr → Bits 64
def setEfer (v : Bits 64) : Sem Unit := do
def spec (reg : PagingMsr) : MsrSpec :=
def validPat (v : Bits 64) : Bool := v.toBytes.all [0#8, 1#8, 4#8, 5#8, 6#8, 7#8].contains
def write (reg : PagingMsr) (v : Bits 64) : Sem Unit :=
end Insn.PagingMsr
end X86
for NXE waits for older stores. -/
inductive Insn.PagingMsr | efer | pat | pkrs
module
namespace Insn.PagingMsr
namespace X86
open Sem
public import X86.Msr.MsrSpec
public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets
