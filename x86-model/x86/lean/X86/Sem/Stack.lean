-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access
public import X86.Sem.Registers

/-! The stack, and jumps. -/

@[expose] public section
namespace X86.Sem
variable {n : Nat}

def stackBits (r : Regs) : Nat :=
  if r.in64BitMode then 64 else if r.ss.big then 32 else 16

/-- The stack pointer plus `delta`, at the width of the stack. -/
def stackOffset (delta : Bits 64) : Sem (Bits 64) := do
  let r ← regs
  pure (Bits.zext 64 (Bits.slice (r.gpr.get .rsp + delta) 0 (stackBits r)))

/-- Bits above the width of the stack are kept, but a 32-bit stack usually clears them. -/
def setStack (v : Bits 64) : Sem Unit := do
  let r ← regs
  let old := r.gpr.get .rsp
  let clears ← usuallyIf .upperRspFree true (stackBits r == 32 && old >>> 32 != 0#64)
  setGpr .rsp (Bits.splice (if clears then 0#64 else old) 0 (Bits.slice v 0 (stackBits r)))

def clearUpperRsp : Sem Unit := do setGpr .rsp ((← gpr .rsp).splice 32 0#32)

def moveStack (delta : Bits 64) : Sem Unit := do setStack ((← gpr .rsp) + delta)

/-- The stack slot `i` places below the stack pointer. -/
def stackSlot (n i : Nat) : Sem Loc := do
  locate .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write

def pushValue (v : Bits n) : Sem Unit := do
  store (← stackSlot n 1) v
  moveStack (-Bits.ofNat 64 (n / 8))
