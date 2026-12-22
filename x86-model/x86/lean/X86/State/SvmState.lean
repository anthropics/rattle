







  (address saveArea : PAddr)
  (seen offered : Option (Bits 8))
  (table root backing : Nat)
  (vmcb host : Vmcb)
  /-- A hypervisor lets interrupts exit in an interrupt shadow, and NMIs even if blocked. -/
  /-- PAUSE instructions left before one exits. -/
  /-- The controls in force, and the host's registers in the same layout. -/
  /-- The highest request at AVIC's last look, and the interrupt that it found deliverable. -/
  /-- The offset and loaded value of each field that VMRUN could not load as written. -/
  /-- VMRUN has yet to deliver the injected event, or a #GP. -/
  /-- What AVIC remembers of PPR, and of the class in service. -/
  adjusted : List (Nat × Bits 64)
  busy : Bits 4
  deriving DecidableEq
  exitsEarly : Bool
  level : Bits 8
  owesEvent : Bool
  pauses : Nat
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a processor holds while it runs an SVM guest. APM 2 15.5. -/
/-- The first half of a VMCB page. The rest holds records, such as the branch stack that an exit
/-- The pages that identify a virtual processor under AVIC: the guest's table of processors and
/-- They share the table or the root. Processors of one guest may use copies of one of the two. -/
@[expose] public section
abbrev Vmcb := Bits 16384
def AvicPages.sameGuest (a b : AvicPages) : Bool := a.table == b.table || a.root == b.root
end X86
module
namespace X86
nested root, and its own backing page. -/
public import X86.Base.Address
saves, which nothing modelled reads. -/
structure AvicPages where
structure SvmGuest where
