


















    (guard : Sem Unit) : Sem Unit :=
    (guard : Sem Unit) : Sem Unit := do
  checkTarget target
  fence .discardRewritten
  fillSlots inOrder slot srcs guard
  if r.in64BitMode then 64 else if r.ss.big then 32 else 16
  let clears ← usuallyIf .upperRspFree true (stackBits r == 32 && old >>> 32 != 0#64)
  let loc ← locate .ss (← stackOffset (Bits.ofNat 64 offset)) size.bytes .read
  let old := r.gpr.get .rsp
  let r ← regs
  let r ← regs
  let v ← load n (← locate .ss (← stackOffset 0#64) (n / 8) .read)
  locate .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write
  modifyRegs fun r => { r with rip := target }
  moveStack (-Bits.ofNat 64 (n / 8))
  moveStack (-Bits.ofNat 64 (srcs.length * (n / 8)))
  moveStack (Bits.ofNat 64 (n / 8))
  pure (Bits.zext 64 (Bits.slice (r.gpr.get .rsp + delta) 0 (stackBits r)))
  pure (Bits.zext 64 (← load size.bits loc))
  pure v
  pushTo (← shows .wordsPushedInOrder) (stackSlot n) srcs guard
  pushTo false (stackSlot n) srcs guard
  setGpr .rsp (Bits.splice (if clears then 0#64 else old) 0 (Bits.slice v 0 (stackBits r)))
  store (← stackSlot n 1) v
  storeFrame inOrder (srcs.zipIdx.map fun x => do return ⟨← x.1, ← slot (x.2 + 1)⟩) guard
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The stack, and jumps. -/
/-- Bits above the width of the stack are kept, but a 32-bit stack usually clears them. -/
/-- CR4.LASS applies when code is fetched, not at the branch. SDM 3A 4.3.2. -/
/-- Go on at `target`. Code that the processor wrote is then current, but for non-temporal stores.
/-- Store to slots 1, 2 and so on, without moving the stack pointer. -/
/-- The pushes of ENTER, PUSHA and a far CALL. -/
/-- The slot `offset` bytes above the stack pointer. -/
/-- The stack pointer plus `delta`, at the width of the stack. -/
/-- The stack slot `i` places below the stack pointer. -/
@[expose] public section
def checkTarget (target : Bits 64) : Sem Unit := void (linearAddress .cs target 1 .execute)
def clearUpperRsp : Sem Unit := do setGpr .rsp ((← gpr .rsp).splice 32 0#32)
def fillSlots (inOrder : Bool) (slot : Nat → Sem Loc) (srcs : List (Sem (MoveSource n)))
def jump (target : Bits 64) : Sem Unit := do
def moveStack (delta : Bits 64) : Sem Unit := do setStack ((← gpr .rsp) + delta)
def popValue (n : Nat) : Sem (Bits n) := do
def pushAll (srcs : List (Sem (MoveSource n))) (guard : Sem Unit) : Sem Unit :=
def pushTo (inOrder : Bool) (slot : Nat → Sem Loc) (srcs : List (Sem (MoveSource n)))
def pushValue (v : Bits n) : Sem Unit := do
def pushWords (srcs : List (Sem (MoveSource n))) (guard : Sem Unit) : Sem Unit := do
def setStack (v : Bits 64) : Sem Unit := do
def stackBits (r : Regs) : Nat :=
def stackOffset (delta : Bits 64) : Sem (Bits 64) := do
def stackSlot (n i : Nat) : Sem Loc := do
def stackWord (size : Size) (offset : Nat) : Sem (Bits 64) := do
end X86.Sem
module
namespace X86.Sem
public import X86.Sem.Access
public import X86.Sem.Registers
SDM 1 10.4.6.2, 3A 11.1.3. -/
variable {n : Nat}
