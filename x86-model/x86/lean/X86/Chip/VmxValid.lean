










       x.capability (if x.hasTrueMsrs then f.trueMsr else f.msr) ||| f.default1,
      (c.mayOmit x.1 && c.vmx.kept x.1 == 0#64)
      (Slot.all.any (guestRights · == x.1) && c.vmx.kept x.1 == definedRights) ||
     x.capability f.msr ==
    ([executiveVmcs, guestSmbase, ioRcx, ioRsi, ioRdi, ioRip] ++ targets).contains field
    (optionalRuns.flatMap fun x => x.fields.map (·, x.needs.any c.vmx.allows)) ++
    [(injectedData, c.has .fred), (originalData, c.has .fred), (extendedInfo, c.has .apx)]
    c.vmx.kept x.1 == (if x.2 then bitsBelow (width x.1) else 0#64) ||
    v.get field &&& writer.kept field &&& reader.kept field
    ∃ v old, c.vmx.inRegion image = c.vmx.inRegion (c.vmx.write v old)
   !c.has .fred || (x.freeErrorCodes && x.nestedExceptions),
   !x.allows .unrestricted || x.savesLongMode,
   !x.narrowAddresses, x.memoryType == writeBackType.toNat, x.cr3TargetLimit ≤ᵇ 256,
   ([.loadUinv, .clearUinv], [.uintr]), ([.loadGuestFred, .loadHostFred, .saveFred], [.fred])]
   (Cr4.ofBits x.cr4.required).vmxe, Bits.subsetOf x.cr4.allowed (Cr4.implemented c),
   (x.cr0 :: x.cr4 :: x.controls.map (·.2)).all fun s => Bits.subsetOf s.required s.allowed,
   Bits.subsetOf (x.capability VmxMsr.secondary) high32, x.allows .host64, x.allows .guest64,
   c.keepsListedFields].all id
   cr0.pe, cr0.pg, Bits.subsetOf x.cr0.allowed (bitsBelow 32),
   Default1Field.all.all fun f =>
   Default1Field.all.all fun f => Bits.subsetOf (x.capability f.msr) (f.default1 ||| high32),
   swappedFeatures.all fun y => !y.1.any x.allows || y.2.any c.has,
  ((moreTargets :: basicRuns).flatMap Run.fields).map (·, true) ++
  [([.loadGuestCet, .loadHostCet], [.cetSs, .cetIbt]), ([.loadGuestPkrs, .loadHostPkrs], [.pks]),
  [x.basic.slice 0 32 == Bits.zext 32 x.revision, 8 <ᵇ x.regionBytes, x.regionBytes ≤ᵇ pageBytes,
  c.has .hypervisor &&
  c.listedFields.all fun x =>
  clear : ∀ v old, (reader.read (writer.inRegion (writer.write v old))).launched = false
  coherent : c.vmxCoherent
  fields : ∀ v old field, (reader.read (writer.inRegion (writer.write v old))).get field =
  let cr0 := Cr0.ofBits x.cr0.required
  let moreTargets : Run := ⟨cr3Targets + 8, c.vmx.cr3TargetLimit - 4, []⟩
  let targets := ((List.range 4).drop c.vmx.cr3TargetLimit).map (cr3Targets + 2 * ·)
  let x := c.vmx
  listed : ∀ field, c.vmx.hasField field → (field, true) ∈ c.listedFields
  onlyCleared : ∀ image, (c.vmx.read image).launched = false →
  onlyKept : ∀ image field, Bits.subsetOf ((c.vmx.read image).get field) (c.vmx.kept field)
  size : reader.regionBytes = writer.regionBytes
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What holds of the VMX of a real processor. SDM 3C 26.8, 27.2 and 27.4.1, 3D Appendices A
/-- A field keeps all its bits if the processor has it, and none if not. Some processors drop the
/-- Controls that load registers of a feature. -/
/-- Fields for system management mode and unused CR3 targets, which a hypervisor may omit. -/
/-- The fields that the manual lists, and whether the processor has them. -/
/-- The MSRs agree with each other, with the features and with the fields. -/
/-- What `writer` leaves at VMCLEAR reads back. -/
@[expose] public section
and B. -/
def CpuModel.keepsListedFields (c : CpuModel) : Bool :=
def CpuModel.listedFields (c : CpuModel) : List (Nat × Bool) :=
def CpuModel.mayOmit (c : CpuModel) (field : Nat) : Bool :=
def CpuModel.vmxCoherent (c : CpuModel) : Bool :=
def swappedFeatures : List (List VmxControl × List Feature) :=
end X86
module
namespace X86
open Insn Vmcs
public import X86.Insn.System.ControlReg
public import X86.Msr.VmxSupport
public import X86.Msr.XsaveOffsets
reserved bits of segment rights. -/
structure CpuModel.ValidVmx (c : CpuModel) : Prop where
structure VmxSupport.Reads (reader writer : VmxSupport) : Prop where
