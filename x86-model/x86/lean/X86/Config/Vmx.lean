








    read := fun _ => { fields := [], launched := true }, write := fun _ old => old }
  /-- Other numbers that VMREAD and VMWRITE accept. Intel erratum SPR153. -/
  /-- The bits of a field that are stored. A field with none does not exist. -/
  /-- The image that VMCLEAR leaves. `VmxSupport.Reads` says that it reads as not launched. -/
  /-- The layout of a VMCS in memory, which is not documented. An image that VMCLEAR could not
  /-- The MSRs from 480H to 493H. -/
  capability : (index : Nat) → Bits 64
  fields : VmcsFields
  have left reads as launched. SDM 3C 27.2 and 27.11.3. -/
  kept : (field : Nat) → Bits 64
  launched : Bool
  read : VmcsImage → Vmcs
  undocumented : (field : Nat) → Bool
  write : Vmcs → (old : VmcsImage) → VmcsImage
  { capability := fun _ => 0#64, kept := fun _ => 0#64, undocumented := fun _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The control structure of VMX, and what is fixed about it. SDM 3C 27. -/
/-- Field values, by the number that VMREAD and VMWRITE take. -/
/-- The bytes of a VMCS page after its 8-byte header. -/
/-- What is fixed about a processor's VMX. -/
@[expose] public section
abbrev VmcsFields := List (Nat × Bits 64)
abbrev VmcsImage := Bits 32704
def VmxSupport.absent : VmxSupport :=
end X86
module
namespace X86
public import X86.Base.Bits
structure Vmcs where
structure VmxSupport where
