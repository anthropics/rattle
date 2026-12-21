-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! What a processor holds while it runs an SVM guest. APM 2 15.5. -/

@[expose] public section
namespace X86

/-- The first half of a VMCB page. The rest holds records, such as the branch stack that an exit
saves, which nothing modelled reads. -/
abbrev Vmcb := Bits 16384

/-- The pages that identify a virtual processor under AVIC: the guest's table of processors and
nested root, and its own backing page. -/
structure AvicPages where
  (table root backing : Nat)
  deriving DecidableEq

/-- They share the table or the root. Processors of one guest may use copies of one of the two. -/
