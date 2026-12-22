





























      byteDistance 16 (a.lane 32 (i / 2)) (shuffled.slice (64 * (i / 4) + 8 * (i % 4)) 32)
    (Bits.onePositions picks).foldl (fun total k => sum.apply total (right.lane 16 k)) row) old left
    Bits.ofLanes 128 16 fun i =>
    Bits.ofLanes 128 16 fun i => byteDistance 16 (a.slice (32 * select.field 2 1 + 8 * i) 32) fixed
    let fixed := b.lane 32 (select.field 0 2)
    let select := control.slice (3 * (block % 2)) 3
    let shuffled := Bits.ofLanes 128 32 fun i => b.lane 32 (control.field (2 * i) 2)
  (List.range (n / w)).foldl (fun total i => total + f (a.lane w i) (b.lane w i)) (Int.ofNat 0)
  Bits.ofFlags m ((List.range count).map fun i => (i, bit i))
  Bits.ofInt w (sumLanes 8 (fun x y => Int.ofNat (max x.toNat y.toNat - min x.toNat y.toNat)) a b)
  Bits.ofLanes n w fun i => f (Bits.lane (b ++ a) w (2 * i)) (Bits.lane (b ++ a) w (2 * i + 1))
  Bits.ofLanes n w fun i => gatherBits w i fun j => x.lane w j == x.lane w i
  Bits.ofList 128 [x.lane 16 best, Bits.ofNat 16 best]
  gatherBits 64 (n / w) fun i => (List.range (n / w)).any fun j => x.lane w i == y.lane w j
  gatherBits 64 (n / w) fun i => Bits.msb (x.lane w i)
  let best := (List.range 8).foldl better 0
  let better := fun best i => if Bits.ult (x.lane 16 i) (x.lane 16 best) then i else best
  mapLanes lane.bits (fun a => shift.op.apply a (count.field 0 64)) x
  sumLanes w (fun x y => left.toInt x * right.toInt y) a b
  zipLanes 16 (fun row picks =>
  | .above => Bits.ult b a
  | .aboveOrEqual => Bits.ule b a
  | .always => true
  | .and => .pand
  | .andn => .pandn
  | .below => Bits.ult a b
  | .belowOrEqual => Bits.ule a b
  | .disjoint => a &&& b == 0#n
  | .equal => a == b
  | .greater => Bits.slt b a
  | .greaterOrEqual => Bits.sle b a
  | .kadd => a + b
  | .kand => a &&& b
  | .kandn => ~~~a &&& b
  | .kor => a ||| b
  | .kxnor => ~~~(a ^^^ b)
  | .kxor => a ^^^ b
  | .less => Bits.slt a b
  | .lessOrEqual => Bits.sle a b
  | .mpsadbw =>
  | .never => false
  | .notEqual => a != b
  | .or => .por
  | .or => a ||| b
  | .overlap => a &&& b != 0#n
  | .pabs => negateIf (Bits.msb a) a
  | .padd => a + b
  | .padds sign => sign.saturate n (sign.toInt a + sign.toInt b)
  | .pand => a &&& b
  | .pandn => ~~~a &&& b
  | .pavg => Bits.ofNat n ((a.toNat + b.toNat + 1) / 2)
  | .phaddsw => .padds .signed
  | .phaddw | .phaddd => .padd
  | .phsubsw => .psubs .signed
  | .phsubw | .phsubd => .psub
  | .pmaddubsw => saturateSigned n (dotProduct 8 .unsigned .signed a b)
  | .pmaddwd => Bits.ofInt n (dotProduct 16 .signed .signed a b)
  | .pmax sign => if sign.toInt a <ᵇ sign.toInt b then b else a
  | .pmin sign => if sign.toInt a <ᵇ sign.toInt b then a else b
  | .pmuldq sign => Bits.zext n (sign.product (Bits.zext (n / 2) a) (Bits.zext (n / 2) b))
  | .pmulh sign => (sign.product a b).slice n n
  | .pmulhrs => (Sign.signed.product a b + Bits.ofNat (2 * n) (2 ^ (n - 2))).slice (n - 1) n
  | .pmull => a * b
  | .por => a ||| b
  | .psign => if b == 0#n then 0#n else negateIf (Bits.msb b) a
  | .psub => a - b
  | .psubs sign => sign.saturate n (sign.toInt a - sign.toInt b)
  | .pxor => a ^^^ b
  | .saturate .signed => saturateSigned w x.toInt
  | .saturate .unsigned => saturateUnsigned w (Int.ofNat x.toNat)
  | .saturate => sign.saturate n (sign.toInt a + v)
  | .shiftv op => op.apply a b.toNat
  | .signed => saturateSigned n v
  | .signed, _ => .signed
  | .truncate => Bits.zext w x
  | .unsigned => saturateUnsigned n v
  | .unsigned, right => right
  | .vbitrev => reverseLanes 1 a
  | .vdbpsadbw =>
  | .vplzcnt => Bits.ofNat n (leadingZeros a)
  | .vpopcnt => Bits.ofNat n (Bits.onePositions a).length
  | .wrap => a + Bits.ofInt n v
  | .xor => .pxor
  | .xor => a ^^^ b
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Results of integer operations on lanes. -/
/-- `f` on each pair of neighbouring lanes of `a`, then of `b`. -/
/-- A product is unsigned only if both factors are. -/
/-- Bit `i` is `bit i` for `i` below `count`, and zero above. -/
/-- Each lane lists the lower lanes equal to it. -/
/-- Rows are 16-bit lanes. The set bits of a left row pick the right rows to add. -/
/-- The 128-bit block numbered `block`. MPSADBW has three control bits for even blocks and three
/-- The lanes of `x` that equal some lane of `y`. -/
/-- The smallest unsigned word, then the first position that holds it. -/
/-- The sum of the absolute differences of unsigned bytes. -/
/-- The top bit of each lane. -/
@[expose] public section
def BitSum.apply (a b : Bits n) : BitSum → Bits n
def BitSum.multiplyAdd (sum : BitSum) (old left right : Bits 256) : Bits 256 :=
def byteDistance (w : Nat) (a b : Bits n) : Bits w :=
def conflicts (w : Nat) (x : Bits n) : Bits n :=
def dotProduct (w : Nat) (left right : Sign) (a b : Bits n) : Int :=
def filled (w : Nat) (b : Bool) : Bits w := if b then Bits.allOnes w else 0#w
def gatherBits (m count : Nat) (bit : Nat → Bool) : Bits m :=
def IntPredicate.holds (a b : Bits n) : IntPredicate → Bool
def LogicOp.packedOp : LogicOp → PackedOp
def MaskOp.apply (a b : Bits n) : MaskOp → Bits n
def minimumWord (x : Bits 128) : Bits 128 :=
def Narrowing.apply (w : Nat) (x : Bits n) : Narrowing → Bits w
def occursIn (w : Nat) (x y : Bits n) : Bits 64 :=
def Overflow.add (sign : Sign) (a : Bits n) (v : Int) : Overflow → Bits n
def PackedOp.apply (a b : Bits n) : PackedOp → Bits n
def PackedUnaryOp.apply (a : Bits n) : PackedUnaryOp → Bits n
def pairwise (w : Nat) (f : Bits w → Bits w → Bits w) (a b : Bits n) : Bits n :=
def PairwiseOp.op : PairwiseOp → PackedOp
def PmaddOp.apply (a b : Bits n) : PmaddOp → Bits n
def product52 (a b : Bits 64) : Bits 104 := Sign.unsigned.product (Bits.zext 52 a) (Bits.zext 52 b)
def shiftLanes (shift : PlainShift) (lane : Size) (x count : Bits n) : Bits n :=
def Sign.saturate (n : Nat) (v : Int) : Sign → Bits n
def Sign.times : Sign → Sign → Sign
def signBits (w : Nat) (x : Bits n) : Bits 64 :=
def SlidingSumOp.apply (control : Bits 8) (block : Nat) (a b : Bits 128) : SlidingSumOp → Bits 128
def sumLanes (w : Nat) (f : Bits w → Bits w → Int) (a b : Bits n) : Int :=
end X86.Insn
for odd ones. -/
module
namespace X86.Insn
public import X86.Arith.Scalar
public import X86.Syntax.Simd
variable {n : Nat}
