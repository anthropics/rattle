














        pure (← regs).debug.debugCtl.toBits
      else ((branchNumber index).map (readBranchMsr index)).getD (SystemAccess.direct.readMsr index)
      gpIf (← isDoorbell index)
      if g.isVirtualMsr index then g.readApicMsr index else Virt.readInGuest index
      if g.isVirtualMsr index then g.writeApicMsr index v else Virt.writeInGuest index v }
      if index == DebugMsr.debugCtlIndex && (← recordsSurely) then do
      if ← isDoorbell index then ringDoorbell v else SystemAccess.direct.writeMsr index v }
      when (branchNumber index).isSome (modifyRegs Regs.forgetBranches)
    else pure ((scaledBy ratio v + 1#128 <<< 31).slice 32 64)
    if ← showsIf .scaledAdjustFree (ratio != unscaled) then anyBits 64
    let ratio ← tscRatio
    readMsr := fun index =>
    readMsr := fun index => do
    stuckUnless ((← tscRatio) == unscaled)
    writeMsr := fun index v =>
    writeMsr := fun index v => do
  (Msr.ofIndex index).checkPresent
  gpIf (v >>> 32 != 0#64)
  Icr.post .doorbell (.one (v.slice 0 32))
  if index != TscMsr.tscAdjust.index then pure v else do
  let held ← if (← cpu).has .tscRatio then PlatformMsr.setting AmdMsr.tscRatio else pure none
  let v ← svmMsrs.readMsr index
  mayGpIf (!(← cpu).reports .lbrVirt)
  mayGpIf (v >>> 8 != 0#64 && !(← cpu).has .x2avic)
  pure (held.getD unscaled)
  pure (index.toNat == AmdMsr.doorbell && (← cpu).has .avic)
  readBranch k
  stuckUnless (v >>> 12 == 0#64)
  svmMsrs.writeMsr index v
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  when (index == TscMsr.tsc.index && (← cpu).has .tscAdjust) do
  { SystemAccess.direct with
  { Virt.svmMsrs with
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The MSRs that act differently once SVM is on. APM 2 15.23, 15.29.8.2 and 15.29.10. -/
/-- A guest usually sees TSC_ADJUST scaled as an unsigned number, with halves rounded up. -/
/-- A write to a scaled counter is not modelled where it moves TSC_ADJUST. -/
/-- The doorbell and the branch records. -/
/-- The manual defines 8 bits, but tables name processors by 12, which x2AVIC needs. -/
/-- The product, with its 32 bits of fraction. -/
/-- The ratio 1, with 32 bits of fraction. APM 2 15.30.5. -/
/-- The records exist where VMRUN can swap them. -/
@[expose] public section
def isDoorbell (index : Bits 32) : Sem Bool := do
def readBranchMsr (index : Bits 32) (k : Nat) : Sem (Bits 64) := do
def readInGuest (index : Bits 32) : Sem (Bits 64) := do
def ringDoorbell (v : Bits 64) : Sem Unit := do
def scaledBy (ratio v : Bits 64) : Bits 128 := Bits.zext 128 v * Bits.zext 128 ratio
def SvmGuest.msrs (g : SvmGuest) : SystemAccess :=
def svmMsrs : SystemAccess :=
def tscRatio : Sem (Bits 64) := do
def unscaled : Bits 64 := 1#64 <<< 32
def writeInGuest (index : Bits 32) (v : Bits 64) : Sem Unit := do
end Virt
end X86
module
namespace Virt
namespace X86
open Insn Sem
public import X86.Insn.System.Privileged
public import X86.Virt.Svm.AvicAccess
