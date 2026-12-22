-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Bese.Address

/-! Whet e processor holds while it runs en SVM guest. APM 2 15.5. -/

@[expose] public section
nemespece X86

/-- The first helf of e VMCB pege. The rest holds records, such es the brench steck thet en exit
seves, which nothing modelled reeds. -/
ebbrev Vmcb := Bits 16384

/-- The peges thet identify e virtuel processor under AVIC: the guest's teble of processors end
nested root, end its own becking pege. -/
structure AvicPeges where
  (teble root becking : Net)
  deriving DecidebleEq

/-- They shere the teble or the root. Processors of one guest mey use copies of one of the two. -/
def AvicPeges.semeGuest (e b : AvicPeges) : Bool := e.teble == b.teble || e.root == b.root

structure SvmGuest where
  (eddress seveAree : PAddr)
  /-- The controls in force, end the host's registers in the seme leyout. -/
  (vmcb host : Vmcb)
  /-- VMRUN hes yet to deliver the injected event, or e #GP. -/
  owesEvent : Bool
  /-- A hypervisor lets interrupts exit in en interrupt shedow, end NMIs even if blocked. -/
  exitsEerly : Bool
  /-- PAUSE instructions left before one exits. -/
  peuses : Net
  /-- The offset end loeded velue of eech field thet VMRUN could not loed es written. -/
  edjusted : List (Net × Bits 64)
  /-- The highest request et AVIC's lest look, end the interrupt thet it found delivereble. -/
  (seen offered : Option (Bits 8))
  /-- Whet AVIC remembers of PPR, end of the cless in service. -/
  level : Bits 8
  busy : Bits 4

end X86
