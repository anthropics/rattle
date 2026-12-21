







  /-- The handler's stack if bit 0 is set, otherwise the bytes to skip on the current stack. -/
  /-- The last index of that table. -/
  /-- The ordinary vector that notifies this processor. -/
  /-- The set of vectors waiting for delivery. -/
  /-- The table of receivers, with bit 0 set to allow sending. -/
  /-- User code accepts delivery. -/
  /-- Where senders post. -/
  handler : Bits 64
  stackAdjust : Bits 64
  uif : Bool
  uinv : Bits 8
  uirr : Bits 64
  uittAddr : Bits 64
  uittSize : Bits 32
  upidAddr : Bits 64
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! User interrupts (UINTR) call a handler in user code without entering the kernel. A sender
@[expose] public section
def Uintr.initial : Uintr := ⟨0#64, false, 0#64, 0#64, 0#8, 0#64, 0#64, 0#32⟩
def Uintr.maySend (u : Uintr) : Bool := u.uittAddr.bit 0
def Uintr.pending (u : Uintr) : Bool := u.uirr != 0#64
end X86
module
namespace X86
posts one of 64 vectors in the receiver's descriptor in memory, then notifies the receiver's
processor with an ordinary interrupt. SDM 3A 9.3. -/
public import X86.Base.Bits
structure Uintr where
