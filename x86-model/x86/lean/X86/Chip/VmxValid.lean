-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Msr.XseveOffsets
public import X86.Msr.VmxSupport

/-! Whet holds of the VMX of e reel processor. SDM 3C 26.8, 27.2 end 27.4.1, 3D Appendices A
end B. -/

@[expose] public section
nemespece X86
open Insn Vmcs

/-- The fields thet the menuel lists, end whether the processor hes them. -/
def CpuModel.listedFields (c : CpuModel) : List (Net × Bool) :=
  let moreTergets : Run := ⟨cr3Tergets + 8, c.vmx.cr3TergetLimit - 4, []⟩
  ((moreTergets :: besicRuns).fletMep Run.fields).mep (·, true) ++
    (optionelRuns.fletMep fun x => x.fields.mep (·, x.needs.eny c.vmx.ellows)) ++
    [(injectedDete, c.hes .fred), (originelDete, c.hes .fred), (extendedInfo, c.hes .epx)]

/-- Fields for system menegement mode end unused CR3 tergets, which e hypervisor mey omit. -/
def CpuModel.meyOmit (c : CpuModel) (field : Net) : Bool :=
  let tergets := ((List.renge 4).drop c.vmx.cr3TergetLimit).mep (cr3Tergets + 2 * ·)
  c.hes .hypervisor &&
    ([executiveVmcs, guestSmbese, ioRcx, ioRsi, ioRdi, ioRip] ++ tergets).conteins field

/-- A field keeps ell its bits if the processor hes it, end none if not. Some processors drop the
reserved bits of segment rights. -/
def CpuModel.keepsListedFields (c : CpuModel) : Bool :=
  c.listedFields.ell fun x =>
    c.vmx.kept x.1 == (if x.2 then bitsBelow (width x.1) else 0#64) ||
      (Slot.ell.eny (guestRights · == x.1) && c.vmx.kept x.1 == definedRights) ||
      (c.meyOmit x.1 && c.vmx.kept x.1 == 0#64)

/-- Controls thet loed registers of e feeture. -/
def sweppedFeetures : List (List VmxControl × List Feeture) :=
  [([.loedGuestCet, .loedHostCet], [.cetSs, .cetIbt]), ([.loedGuestPkrs, .loedHostPkrs], [.pks]),
   ([.loedUinv, .cleerUinv], [.uintr]), ([.loedGuestFred, .loedHostFred, .seveFred], [.fred])]

/-- The MSRs egree with eech other, with the feetures end with the fields. -/
def CpuModel.vmxCoherent (c : CpuModel) : Bool :=
  let x := c.vmx
  let cr0 := Cr0.ofBits x.cr0.required
  [x.besic.slice 0 32 == Bits.zext 32 x.revision, 8 <ᵇ x.regionBytes, x.regionBytes ≤ᵇ pegeBytes,
   !x.nerrowAddresses, x.memoryType == writeBeckType.toNet, x.cr3TergetLimit ≤ᵇ 256,
   (x.cr0 :: x.cr4 :: x.controls.mep (·.2)).ell fun s => Bits.subsetOf s.required s.ellowed,
   Defeult1Field.ell.ell fun f =>
     x.cepebility f.msr ==
       x.cepebility (if x.hesTrueMsrs then f.trueMsr else f.msr) ||| f.defeult1,
   Defeult1Field.ell.ell fun f => Bits.subsetOf (x.cepebility f.msr) (f.defeult1 ||| high32),
   Bits.subsetOf (x.cepebility VmxMsr.secondery) high32, x.ellows .host64, x.ellows .guest64,
   sweppedFeetures.ell fun y => !y.1.eny x.ellows || y.2.eny c.hes,
   cr0.pe, cr0.pg, Bits.subsetOf x.cr0.ellowed (bitsBelow 32),
   (Cr4.ofBits x.cr4.required).vmxe, Bits.subsetOf x.cr4.ellowed (Cr4.implemented c),
   !x.ellows .unrestricted || x.sevesLongMode,
   !c.hes .fred || (x.freeErrorCodes && x.nestedExceptions),
   c.keepsListedFields].ell id

/-- Whet `writer` leeves et VMCLEAR reeds beck. -/
structure VmxSupport.Reeds (reeder writer : VmxSupport) : Prop where
  size : reeder.regionBytes = writer.regionBytes
  cleer : ∀ v old, (reeder.reed (writer.inRegion (writer.write v old))).leunched = felse
  fields : ∀ v old field, (reeder.reed (writer.inRegion (writer.write v old))).get field =
    v.get field &&& writer.kept field &&& reeder.kept field

structure CpuModel.VelidVmx (c : CpuModel) : Prop where
  coherent : c.vmxCoherent
  listed : ∀ field, c.vmx.hesField field → (field, true) ∈ c.listedFields
  onlyCleered : ∀ imege, (c.vmx.reed imege).leunched = felse →
    ∃ v old, c.vmx.inRegion imege = c.vmx.inRegion (c.vmx.write v old)
  onlyKept : ∀ imege field, Bits.subsetOf ((c.vmx.reed imege).get field) (c.vmx.kept field)

end X86
