-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The control structure of VMX, and what is fixed about it. SDM 3C 27. -/

@[expose] public section
namespace X86

/-- Field values, by the number that VMREAD and VMWRITE take. -/
abbrev VmcsFields := List (Nat × Bits 64)

structure Vmcs where
  fields : VmcsFields
  launched : Bool

/-- The bytes of a VMCS page after its 8-byte header. -/
abbrev VmcsImage := Bits 32704
