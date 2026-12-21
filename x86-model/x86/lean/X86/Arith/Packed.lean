-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Scalar
public import X86.Syntax.Simd

/-! Results of integer operations on lanes. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def Sign.saturate (n : Nat) (v : Int) : Sign → Bits n
  | .unsigned => saturateUnsigned n v
  | .signed => saturateSigned n v

def Narrowing.apply (w : Nat) (x : Bits n) : Narrowing → Bits w
  | .truncate => Bits.zext w x
  | .saturate .signed => saturateSigned w x.toInt
  | .saturate .unsigned => saturateUnsigned w (Int.ofNat x.toNat)

def PackedOp.apply (a b : Bits n) : PackedOp → Bits n
  | .padd => a + b
  | .psub => a - b
  | .pand => a &&& b
  | .pandn => ~~~a &&& b
  | .por => a ||| b
  | .pxor => a ^^^ b
  | .pavg => Bits.ofNat n ((a.toNat + b.toNat + 1) / 2)
  | .pmull => a * b
  | .padds sign => sign.saturate n (sign.toInt a + sign.toInt b)
  | .psubs sign => sign.saturate n (sign.toInt a - sign.toInt b)
  | .pmin sign => if sign.toInt a <ᵇ sign.toInt b then a else b
  | .pmax sign => if sign.toInt a <ᵇ sign.toInt b then b else a
  | .pmulh sign => (sign.product a b).slice n n
  | .pmulhrs => (Sign.signed.product a b + Bits.ofNat (2 * n) (2 ^ (n - 2))).slice (n - 1) n
  | .pmuldq sign => Bits.zext n (sign.product (Bits.zext (n / 2) a) (Bits.zext (n / 2) b))
  | .psign => if b == 0#n then 0#n else negateIf (Bits.msb b) a
  | .shiftv op => op.apply a b.toNat

def LogicOp.packedOp : LogicOp → PackedOp
  | .and => .pand
  | .andn => .pandn
  | .or => .por
  | .xor => .pxor

def PackedUnaryOp.apply (a : Bits n) : PackedUnaryOp → Bits n
  | .pabs => negateIf (Bits.msb a) a
  | .vplzcnt => Bits.ofNat n (leadingZeros a)
  | .vpopcnt => Bits.ofNat n (Bits.onePositions a).length
  | .vbitrev => reverseLanes 1 a

def PairwiseOp.op : PairwiseOp → PackedOp
  | .phaddw | .phaddd => .padd
  | .phsubw | .phsubd => .psub
  | .phaddsw => .padds .signed
  | .phsubsw => .psubs .signed

/-- `f` on each pair of neighbouring lanes of `a`, then of `b`. -/
def pairwise (w : Nat) (f : Bits w → Bits w → Bits w) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (Bits.lane (b ++ a) w (2 * i)) (Bits.lane (b ++ a) w (2 * i + 1))

def sumLanes (w : Nat) (f : Bits w → Bits w → Int) (a b : Bits n) : Int :=
  (List.range (n / w)).foldl (fun total i => total + f (a.lane w i) (b.lane w i)) (Int.ofNat 0)

def dotProduct (w : Nat) (left right : Sign) (a b : Bits n) : Int :=
  sumLanes w (fun x y => left.toInt x * right.toInt y) a b

/-- The sum of the absolute differences of unsigned bytes. -/
def byteDistance (w : Nat) (a b : Bits n) : Bits w :=
  Bits.ofInt w (sumLanes 8 (fun x y => Int.ofNat (max x.toNat y.toNat - min x.toNat y.toNat)) a b)

def PmaddOp.apply (a b : Bits n) : PmaddOp → Bits n
  | .pmaddwd => Bits.ofInt n (dotProduct 16 .signed .signed a b)
  | .pmaddubsw => saturateSigned n (dotProduct 8 .unsigned .signed a b)

/-- The 128-bit block numbered `block`. MPSADBW has three control bits for even blocks and three
for odd ones. -/
def SlidingSumOp.apply (control : Bits 8) (block : Nat) (a b : Bits 128) : SlidingSumOp → Bits 128
  | .mpsadbw =>
