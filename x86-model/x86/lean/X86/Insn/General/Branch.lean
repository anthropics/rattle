















      guard
      let target ← load size.bits (← locate .ss (← stackOffset 0#64) size.bytes .read)
      pure target
      store (← stackSlot size.bits 1) next
      whenShown .returnTargetCheckedFirst (checkTarget (Bits.zext 64 target))
    addSsp (-slot)
    addSsp (Bits.ofNat 64 (shadowBits size / 8))
    addSsp (Bits.ofNat 64 (shadowBits size / 8))
    callTo size.size (← target.read) true
    guard
    jumpIf (← i.taken) size.size offset
    jumpTo size (← relativeTarget size offset)
    jumpTo size.size (← popReturn size.size)
    jumpTo size.size (← target.read)
    let (target, saved) ← inTurn .shadowOrderFree top (loadShadow (shadowBits size) r.ssp)
    let early ← quirk .shadowPushedFirst
    let push : Sem Unit := do
    let saved := if ← showsIf .shadowSavesWholeIp (size == .b16) then r.rip else Bits.zext 64 next
    let shadow := storeShadow (r.ssp - slot) (Bits.zext (shadowBits size) saved)
    let ssp := (← regs).ssp
    let top : Sem (Bits size.bits) := do
    moveStack (-Bits.ofNat 64 size.bytes)
    moveStack (Bits.ofNat 64 size.bytes)
    moveStack (Bits.zext 64 popBytes)
    persist fun s => { s with ssp := ssp }))
    pure ((← readGpr counter.size .rcx).toNat != 0 && op.continues (← regs).flags)
    pure target
    pure true
    pushValue next
    raiseIf (Bits.zext (shadowBits size) target != saved) (.controlProtection .nearReturn)
    tracking.apply
    tracking.apply
    void (parAllUnder .shadowOrderFree (if early then [shadow, push] else [push, shadow]))
    whenShownIf .lastBranchFaults (!r.in64BitMode && r.rip == Bits.zext 64 r.cs.limit + 1#64) gp
    writeGpr counter.size .rcx ((← readGpr counter.size .rcx) - 1#counter.bits)
  -- A CALL to the next instruction, used to read RIP, leaves the shadow stack alone.
  else do
  else popValue size.bits
  if r.shadowActive then do
  if shadowed && r.shadowActive then do
  jumpTo size target
  let check := checkTarget (Bits.zext 64 target)
  let early := beforeFault check (whenShown .badCallChecksStack (void (stackSlot size.bits 1)))
  let next := Bits.zext size.bits r.rip
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let slot := Bits.ofNat 64 (shadowBits size / 8)
  match i with
  popAtFault size check
  pure (Bits.zext size.bits ((← regs).rip + offset))
  pushReturn size shadowed (unlessShown .badCallPushes early)
  when (r.shadowActive && !r.in64BitMode) (beforeFault check (maybe do
  when (t == .tracked || !(← regs).cetControl.noTrackEn) waitUnlessSuppressed
  when taken do
  | .call size offset => do callTo size.size (← relativeTarget size.size offset) (offset != 0#64)
  | .callIndirect tracking size target => do
  | .jcc _ _ _ | .jrcxz _ _ _ | .loop _ _ _ _ => true
  | .jcc _ size offset | .jrcxz _ size offset => do jumpIf (← i.taken) size.size offset
  | .jcc cond _ _ => do return cond.holds (← regs).flags
  | .jmp _ _ | .jmpabs _ | .jmpIndirect _ _ _ | .call _ _ | .callIndirect _ _ _ | .ret _ _ =>
  | .jmp size offset => do jumpTo size.size (← relativeTarget size.size offset)
  | .jmpabs target => jump target
  | .jmpIndirect tracking size target => do
  | .jrcxz counter _ _ => do return (← readGpr counter.size .rcx).toNat == 0
  | .loop _ counter size offset => do
  | .loop op counter _ _ => do
  | .ret size popBytes => do
  | _ => false
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Near jumps, calls and returns. -/
/-- `guard` runs before the ordinary push, perhaps after the push to the shadow stack. -/
/-- A 16-bit address takes 32 bits of shadow stack. -/
/-- A bad target faults before or after the push, or once the stack slot is checked. -/
/-- Outside 64-bit mode a fault after the push may pop the shadow stack, even if the call pushed
/-- Whether the instruction branches. A loop has already counted down. -/
@[expose] public section
def Branch.conditional : Branch → Bool
def Branch.run (i : Branch) : Sem Unit :=
def Branch.taken : Branch → Sem Bool
def callTo (size : Size) (target : Bits size.bits) (shadowed : Bool) : Sem Unit := do
def jumpIf (taken : Bool) (size : Size) (offset : Bits 64) : Sem Unit := do
def jumpTo (size : Size) (target : Bits size.bits) : Sem Unit := jump (Bits.zext 64 target)
def popAtFault (size : Size) (check : Sem Unit) : Sem Unit := do
def popReturn (size : Size) : Sem (Bits size.bits) := do
def pushReturn (size : Size) (shadowed : Bool) (guard : Sem Unit) : Sem Unit := do
def relativeTarget (size : Size) (offset : Bits 64) : Sem (Bits size.bits) := do
def shadowBits (size : Size) : Nat := max 32 size.bits
def Tracking.apply (t : Tracking) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
nothing there. -/
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite
public import X86.Sem.Stack
public import X86.Syntax.General
