
















        (shiftFlags (direction.pick .shld .shrd) a x k (direction.lastOut a k) false true)
      (rotateFlags (direction.pick .rcl .rcr) a (Bits.zext size.bits x) k (Bits.msb x)).write
      effect.write (op.flags a x k (op.carry a x k) (count.isDirect dst) (← op.loose size.bits k))
      shiftWithFlags count k (fun a => direction.shiftIn a b k) dst fun a x => effect.write
    (count : ShiftCount) (k : Nat) (dst : Ndd (RegMem size) (RegMem size)) : Sem Unit := do
    (dst : Ndd (RegMem size) (RegMem size)) (flags : (old new : Bits size.bits) → Sem Unit) :
    (freeCarry freeOverflow : Bool) : FlagChange :=
    [a, x, Bits.ofNat n k]
    effect.write (undefinedFlags (direction.pick .shld .shrd) [a, fill, Bits.ofNat size.bits k])
    if size.bits <ᵇ k then shiftTooFar effect direction b count k dst else
    if skips then readMem size a else modifyMem .unlocked a f
    let a ← shiftBy k (fun a => Bits.zext size.bits (direction.rotateWithCarry carry a k)) dst
    let b ← readGpr size.size fill
    let carry := (← regs).flags.cf
    let k := Bits.field (← gpr count) 0 (countBits size.size)
    let k ← count.masked size
    let k ← count.masked size
    let k ← count.masked size.size
    let skips ← showsIf .shiftByZeroSkipsStore (k == 0)
    let x := direction.rotateWithCarry carry a k
    Ndd (RegMem size) (RegMem size) → Sem (Bits size.bits)
    Sem Unit := do
    shiftWithFlags count k (fun a => op.apply a k) dst fun a x => do
    when (k != 0)
    writeGpr size.size dst (plain.op.apply (← src.read) k)
    writeGpr size.size dst (ShiftOp.ror.apply (← src.read) count.toNat)
  .leaving (fun f => resultFlags x (movedFlags a x carry f)) (.af :: cf ++ of) u
  else .leaving (movedFlags a x carry) [.of] u [a, x, Bits.ofNat n k]
  if k == 1 then .exact (movedFlags a x carry)
  let a ← shiftBy k f dst
  let cf := if freeCarry then [Flag.cf] else []
  let f ← undefinedResult (direction.pick .longShld .longShrd) size.bits
  let of := if freeOverflow && k != 1 then [Flag.of] else []
  pure (Bits.field (← count.read) 0 (countBits size))
  shiftWithFlags count k (fun a => f [a.toNat, fill.toNat, k]) dst fun a _ =>
  when (k != 0 && count.isConstant) (dst.unlocked.flagsFirst fun a => flags a (f a))
  when (k != 0) (flags a (f a))
  { f with cf := carry, of := Bits.msb a != Bits.msb x }
  | .carryRotate direction size dst count => do  -- RCL RCR
  | .cl => false
  | .doubleShift direction size dst fill count effect => do  -- SHLD SHRD
  | .imm _ => true
  | .imm _, .inPlace (.reg _) | .imm _, .into _ (.reg _) => true
  | .inPlace (.mem a) => do
  | .rol => rotateFlags (if direct then .rolImm else .rol) a x k carry
  | .rol | .ror => pure false
  | .ror => rotateFlags (if direct then .rorImm else .ror) a x k carry
  | .rorx size dst src count => do
  | .sar => shiftFlags .sar a x k carry false loose
  | .sar => shows .sarFreesOverflow
  | .shift op size dst count effect => do
  | .shiftx plain size dst src count => do  -- SHLX SHRX SARX
  | .shl => shiftFlags .shl a x k carry loose true
  | .shl | .shr => do return n ≤ᵇ k && (← quirk .longShiftFreesCarry)
  | .shr => shiftFlags .shr a x k carry loose true
  | _, _ => false
  | dst => dst.unlocked.modify f
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Shifts and rotates. -/
/-- A `direct` shift is of a register by a constant. -/
/-- AF is undefined, and so are CF and OF if said so. OF is defined for a count of one. -/
/-- Apply `f`, a shift by `k`, and return the old value. -/
/-- Apply `f`, a shift by `k`, and set the flags from the old and new values. -/
/-- CF and OF after a shift or rotate of `a` to `x` by a count other than zero. -/
/-- Leave the result and the flags undefined. -/
/-- Whether the processor leaves one more flag undefined: CF after a long shift, OF after SAR. -/
@[expose] public section
def movedFlags (a x : Bits n) (carry : Bool) (f : Flags) : Flags :=
def rotateFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool) : FlagChange :=
def Shift.run : Shift → Sem Unit
def shiftBy (k : Nat) (f : Bits size.bits → Bits size.bits) :
def ShiftCount.isConstant : ShiftCount → Bool
def ShiftCount.isDirect : ShiftCount → Ndd (RegMem size) (RegMem size) → Bool
def ShiftCount.masked (count : ShiftCount) (size : Size) : Sem Nat := do
def shiftFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool)
def ShiftOp.flags (a x : Bits n) (k : Nat) (carry direct loose : Bool) : ShiftOp → FlagChange
def ShiftOp.loose (n k : Nat) : ShiftOp → Sem Bool
def shiftTooFar (effect : FlagEffect) (direction : Direction) (fill : Bits size.bits)
def shiftWithFlags (count : ShiftCount) (k : Nat) (f : Bits size.bits → Bits size.bits)
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.General.FlagChange
variable {n : Nat} {size : Size}
