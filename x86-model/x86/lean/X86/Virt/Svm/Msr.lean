-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Privileged
public import X86.Virt.Svm.AvicAccess

/-! The MSRs that act differently once SVM is on. APM 2 15.23, 15.29.8.2 and 15.29.10. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Virt

def isDoorbell (index : Bits 32) : Sem Bool := do
  pure (index.toNat == AmdMsr.doorbell && (← cpu).has .avic)

/-- The manual defines 8 bits, but tables name processors by 12, which x2AVIC needs. -/
def ringDoorbell (v : Bits 64) : Sem Unit := do
  gpIf (v >>> 32 != 0#64)
  mayGpIf (v >>> 8 != 0#64 && !(← cpu).has .x2avic)
  stuckUnless (v >>> 12 == 0#64)
  unlessShown .apicWriteKeepsBuffer (fence .drain)
  Icr.post .doorbell (.one (v.slice 0 32))

/-- The records exist where VMRUN can swap them. -/
def readBranchMsr (index : Bits 32) (k : Nat) : Sem (Bits 64) := do
  (Msr.ofIndex index).checkPresent
  mayGpIf (!(← cpu).reports .lbrVirt)
  readBranch k

/-- The doorbell and the branch records. -/
def svmMsrs : SystemAccess :=
  { SystemAccess.direct with
    readMsr := fun index => do
      gpIf (← isDoorbell index)
      if index == DebugMsr.debugCtlIndex && (← recordsSurely) then do
        pure (← regs).debug.debugCtl.toBits
      else ((branchNumber index).map (readBranchMsr index)).getD (SystemAccess.direct.readMsr index)
