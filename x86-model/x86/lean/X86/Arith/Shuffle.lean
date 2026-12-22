
























      (i / group * group + control.field (half * i % 8) half)
    Bits.lane (if i % 2 == 0 then a else b) w ((half.index * (n / w) + i) / 2)
    Bits.lane (if i % group <ᵇ half then a else b) w
    Bits.ofLanes 128 w fun i => Bits.lane (y.lane 128 b ++ x.lane 128 b) w (2 * i + parity)
    if control.bit (4 * i + 3) then 0#128 else Bits.lane (b ++ a) 128 (control.field (4 * i) 2)
    sign.saturate size.narrow.bits (Bits.toInt (Bits.lane (b ++ a) size.wide.bits i))
  Bits.ofLanes 256 128 fun i =>
  Bits.ofLanes n 128 fun b =>
  Bits.ofLanes n size.narrow.bits fun i =>
  Bits.ofLanes n w fun i =>
  Bits.ofLanes n w fun i =>
  Bits.ofLanes n w fun i => Bits.lane (if takeRight i then b else a) w i
  Bits.ofLanes n w fun i => if Bits.bit selected (i % (128 / w)) then x.lane w i else 0#w
  Bits.ofLanes n w fun i => x.lane w (i / 2 * 2 + half.index)
  blendLanes 8 (laneSign 8 indices) (zipLanes (blockBits n) (pickLanes 8) table indices) 0#n
  let half := group / 2
  let words := x.lane 64 half.index
  mapLanes 8 (fun k => Bits.slice (x ++ x) (k.toNat % 64) 8) positions
  mapLanes w (fun k => table.lane w (k.toNat % (m / w))) indices
  setLanes 0#n (lanes.zipIdx.map fun l => (l.1, x.lane w l.2))
  setLanes rest (lanes.zipIdx.map fun l => (l.2, x.lane w l.1))
  setLanes x [(half.index, shuffleGroups 16 4 control words words)]
  | .b32 => zipLanes 128 (pickLanes 32) table indices
  | .b64 => zipLanes 128 (pickLanes 64) table (indices >>> 1)
  | .left => x <<< k
  | .pshufd | .vpermilps => shuffleGroups 32 4 control x x
  | .pshufhw => mapLanes (blockBits n) (shuffleWords .high control) x
  | .pshuflw => mapLanes (blockBits n) (shuffleWords .low control) x
  | .right => x >>> k
  | .vperm => pickLanes w b a
  | .vpermi2 => pickLanes w (b ++ a) old
  | .vpermilpd => shuffleGroups 64 2 control x x
  | .vpermq | .vpermpd => shuffleGroups 64 4 control x x
  | .vpermt2 => pickLanes w (b ++ old) a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Results of shuffles, blends and packs. -/
/-- A 64-bit index starts at bit 1. -/
/-- A negative index gives zero. -/
/-- Four bits of `control` per block: a block of either source, or zero. -/
/-- In each 128 bits, the even or odd lanes of `x` followed by those of `y`. -/
/-- In each group of two or four lanes, the low half comes from `a` and the high half from `b`.
/-- Indices wrap at the size of the table. -/
/-- One lane of each pair, copied to both. -/
/-- The bytes of `x` that start at the given bit positions, wrapping at the top. -/
/-- The given lanes of `x`, written over the lowest lanes of `rest`. -/
/-- The lowest lanes of `x`, moved to the given lanes. -/
/-- Zero the lanes of each 128 bits that are not selected. -/
@[expose] public section
def alignRight (start : Nat) (high low : Bits n) : Bits n := Bits.slice (high ++ low) start n
def alternateLanes (w parity : Nat) (x y : Bits n) : Bits n :=
def blendLanes (w : Nat) (takeRight : Nat → Bool) (a b : Bits n) : Bits n :=
def bytesAt (positions x : Bits 64) : Bits 64 :=
def chooseBlocks (control : Byte) (a b : Bits 256) : Bits 256 :=
def compressLanes (w : Nat) (lanes : List Nat) (rest x : Bits n) : Bits n :=
def Direction.shift (x : Bits n) (k : Nat) : Direction → Bits n
def duplicate (w : Nat) (half : Half) (x : Bits n) : Bits n :=
def expandLanes (w : Nat) (lanes : List Nat) (x : Bits n) : Bits n :=
def keepLanes (w : Nat) (selected : Bits 4) (x : Bits n) : Bits n :=
def laneSign (w : Nat) (x : Bits n) (i : Nat) : Bool := Bits.msb (x.lane w i)
def packBlock (sign : Sign) (size : PackSize) (a b : Bits n) : Bits n :=
def pickInBlocks (table indices : Bits n) : Size32Up → Bits n
def pickLanes (w : Nat) (table : Bits m) (indices : Bits n) : Bits n :=
def replicate (n : Nat) (x : Bits m) : Bits n := Bits.ofLanes n m fun _ => x
def shuffleBytes (table indices : Bits n) : Bits n :=
def shuffleGroups (w group : Nat) (control : Byte) (a b : Bits n) : Bits n :=
def ShuffleOp.apply (control : Byte) (x : Bits n) : ShuffleOp → Bits n
def shuffleWords (half : Half) (control : Byte) (x : Bits n) : Bits n :=
def unpackBlock (half : Half) (w : Nat) (a b : Bits n) : Bits n :=
def VpermOp.apply (w : Nat) (old a b : Bits n) : VpermOp → Bits n
end X86.Insn
module
namespace X86.Insn
public import X86.Arith.Packed
public import X86.Syntax.LaneSize
public import X86.Syntax.VecShape
Successive fields of `control` number the lanes taken. -/
variable {n m : Nat}
