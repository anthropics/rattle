-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! User interrupts (UINTR) call a handler in user code without entering the kernel. A sender
posts one of 64 vectors in the receiver's descriptor in memory, then notifies the receiver's
processor with an ordinary interrupt. SDM 3A 9.3. -/

@[expose] public section
namespace X86

structure Uintr where
  /-- The set of vectors waiting for delivery. -/
  uirr : Bits 64
  /-- User code accepts delivery. -/
  uif : Bool
  handler : Bits 64
