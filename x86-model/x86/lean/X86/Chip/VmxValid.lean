-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Msr.XsaveOffsets
public import X86.Msr.VmxSupport

/-! What holds of the VMX of a real processor. SDM 3C 26.8, 27.2 and 27.4.1, 3D Appendices A
and B. -/

@[expose] public section
namespace X86
open Insn Vmcs

/-- The fields that the manual lists, and whether the processor has them. -/
def CpuModel.listedFields (c : CpuModel) : List (Nat × Bool) :=
  let moreTargets : Run := ⟨cr3Targets + 8, c.vmx.cr3TargetLimit - 4, []⟩
  ((moreTargets :: basicRuns).flatMap Run.fields).map (·, true) ++
    (optionalRuns.flatMap fun x => x.fields.map (·, x.needs.any c.vmx.allows)) ++
    [(injectedData, c.has .fred), (originalData, c.has .fred), (extendedInfo, c.has .apx)]

/-- Fields for system management mode and unused CR3 targets, which a hypervisor may omit. -/
def CpuModel.mayOmit (c : CpuModel) (field : Nat) : Bool :=
  let targets := ((List.range 4).drop c.vmx.cr3TargetLimit).map (cr3Targets + 2 * ·)
  c.has .hypervisor &&
    ([executiveVmcs, guestSmbase, ioRcx, ioRsi, ioRdi, ioRip] ++ targets).contains field

/-- A field keeps all its bits if the processor has it, and none if not. Some processors drop the
reserved bits of segment rights. -/
def CpuModel.keepsListedFields (c : CpuModel) : Bool :=
  c.listedFields.all fun x =>
    c.vmx.kept x.1 == (if x.2 then bitsBelow (width x.1) else 0#64) ||
      (Slot.all.any (guestRights · == x.1) && c.vmx.kept x.1 == definedRights) ||
      (c.mayOmit x.1 && c.vmx.kept x.1 == 0#64)

/-- Controls that load registers of a feature. -/
def swappedFeatures : List (List VmxControl × List Feature) :=
