-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Lanes
public import X86.Syntax.General

/-! Results, flags and conditions of integer operations. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def AluOp.apply (a b : Bits n) : AluOp → Bits n
  | .add => a + b
  | .sub => a - b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

def CarryOp.apply (carry : Bool) (a b : Bits n) : CarryOp → Bits n
  | .adc => a + b + Bits.ofBool n carry
  | .sbb => a - b - Bits.ofBool n carry

def UnaryOp.apply (a : Bits n) : UnaryOp → Bits n
  | .inc => a + 1#n
  | .dec => a - 1#n
  | .neg => -a

def Adjusted.apply (a correction : Bits n) : Adjusted → Bits n
  | .sum => a + correction
  | .difference => a - correction

/-- How many low bits of a shift count are used. -/
def countBits : Size → Nat
  | .b64 => 6
  | _ => 5

def ShiftOp.apply (a : Bits n) (k : Nat) : ShiftOp → Bits n
  | .shl => a <<< min k n
  | .shr => a >>> k
  | .sar => Bits.sshiftRight a k
  | .rol => (a <<< (k % n)) ||| (a >>> (n - k % n))
  | .ror => (a >>> (k % n)) ||| (a <<< (n - k % n))

def PlainShift.op : PlainShift → ShiftOp
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

def ShiftOp.carry (a x : Bits n) (k : Nat) : ShiftOp → Bool
  | .shl => k ≤ᵇ n && a.bit (n - k)
  | .shr => a.bit (k - 1)
  | .sar => a.bit (min (k - 1) (n - 1))
  | .rol => x.bit 0
  | .ror => Bits.msb x

def Direction.pick {α : Type} (left right : α) : Direction → α
  | .left => left
  | .right => right

def Sign.pick {α : Type} (unsigned signed : α) : Sign → α
  | .unsigned => unsigned
  | .signed => signed

def Half.pick {α : Type} (low high : α) : Half → α
  | .low => low
  | .high => high

def Adjusted.pick {α : Type} (sum difference : α) : Adjusted → α
  | .sum => sum
  | .difference => difference

/-- The carry rotates as the top bit of a wider word. -/
def Direction.rotateWithCarry (carry : Bool) (a : Bits n) (k : Nat) : Direction → Bits (1 + n)
  | .left => ShiftOp.rol.apply (Bits.ofBool 1 carry ++ a) k
  | .right => ShiftOp.ror.apply (Bits.ofBool 1 carry ++ a) k

/-- Shift `a` by `k ≤ n`, filling from `b`. -/
def Direction.shiftIn (a b : Bits n) (k : Nat) : Direction → Bits n
  | .left => Bits.slice (a ++ b) (n - k) n
  | .right => Bits.slice (b ++ a) k n

def Direction.lastOut (a : Bits n) (k : Nat) : Direction → Bool
  | .left => a.bit (n - k)
  | .right => a.bit (k - 1)

def Sign.extend (m : Nat) (x : Bits n) : Sign → Bits m
  | .unsigned => Bits.zext m x
  | .signed => Bits.sext m x

def Sign.toInt (x : Bits n) : Sign → Int
  | .unsigned => Int.ofNat x.toNat
  | .signed => x.toInt

def Sign.negative (x : Bits n) : Sign → Bool
  | .unsigned => false
  | .signed => Bits.msb x

/-- `x` does not fit in `m` bits. -/
def Sign.overflows (sign : Sign) (m : Nat) (x : Bits n) : Bool := sign.extend n (Bits.zext m x) != x

