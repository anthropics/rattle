-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Arith.Scalar
public import X86.Sem.Stack

/-! Near jumps, calls and returns. -/

@[expose] public section
namespace X86.Insn
open Sem

def relativeTarget (size : Size) (offset : Bits 64) : Sem (Bits size.bits) := do
  pure (Bits.zext size.bits ((← regs).rip + offset))

def jumpTo (size : Size) (target : Bits size.bits) : Sem Unit := jump (Bits.zext 64 target)

def jumpIf (taken : Bool) (size : Size) (offset : Bits 64) : Sem Unit := do
  let r ← regs
  when taken do
    whenShownIf .lastBranchFaults (!r.in64BitMode && r.rip == Bits.zext 64 r.cs.limit + 1#64) gp
    jumpTo size (← relativeTarget size offset)

/-- A 16-bit address takes 32 bits of shadow stack. -/
def shadowBits (size : Size) : Nat := max 32 size.bits

/-- `guard` runs before the ordinary push, perhaps after the push to the shadow stack. -/
def pushReturn (size : Size) (shadowed : Bool) (guard : Sem Unit) : Sem Unit := do
  let r ← regs
  let next := Bits.zext size.bits r.rip
  let slot := Bits.ofNat 64 (shadowBits size / 8)
  if shadowed && r.shadowActive then do
    let push : Sem Unit := do
      guard
      store (← stackSlot size.bits 1) next
    let saved := if ← showsIf .shadowSavesWholeIp (size == .b16) then r.rip else Bits.zext 64 next
    let shadow := storeShadow (r.ssp - slot) (Bits.zext (shadowBits size) saved)
    let early ← quirk .shadowPushedFirst
    void (parAllUnder .shadowOrderFree (if early then [shadow, push] else [push, shadow]))
    moveStack (-Bits.ofNat 64 size.bytes)
    addSsp (-slot)
  else do
    guard
    pushValue next

def popReturn (size : Size) : Sem (Bits size.bits) := do
  let r ← regs
  if r.shadowActive then do
    let top : Sem (Bits size.bits) := do
      let target ← load size.bits (← locate .ss (← stackOffset 0#64) size.bytes .read)
      whenShown .returnTargetCheckedFirst (checkTarget (Bits.zext 64 target))
      pure target
    let (target, saved) ← inTurn .shadowOrderFree top (loadShadow (shadowBits size) r.ssp)
    raiseIf (Bits.zext (shadowBits size) target != saved) (.controlProtection .nearReturn)
    moveStack (Bits.ofNat 64 size.bytes)
