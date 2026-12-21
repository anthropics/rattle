-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Packed
public import X86.Syntax.LaneSize
public import X86.Syntax.VecShape

/-! Results of shuffles, blends and packs. -/

@[expose] public section
namespace X86.Insn
variable {n m : Nat}

def packBlock (sign : Sign) (size : PackSize) (a b : Bits n) : Bits n :=
  Bits.ofLanes n size.narrow.bits fun i =>
    sign.saturate size.narrow.bits (Bits.toInt (Bits.lane (b ++ a) size.wide.bits i))

def unpackBlock (half : Half) (w : Nat) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i =>
    Bits.lane (if i % 2 == 0 then a else b) w ((half.index * (n / w) + i) / 2)

/-- In each group of two or four lanes, the low half comes from `a` and the high half from `b`.
Successive fields of `control` number the lanes taken. -/
def shuffleGroups (w group : Nat) (control : Byte) (a b : Bits n) : Bits n :=
  let half := group / 2
  Bits.ofLanes n w fun i =>
    Bits.lane (if i % group <ᵇ half then a else b) w
      (i / group * group + control.field (half * i % 8) half)

def shuffleWords (half : Half) (control : Byte) (x : Bits n) : Bits n :=
  let words := x.lane 64 half.index
  setLanes x [(half.index, shuffleGroups 16 4 control words words)]

def ShuffleOp.apply (control : Byte) (x : Bits n) : ShuffleOp → Bits n
  | .pshuflw => mapLanes (blockBits n) (shuffleWords .low control) x
  | .pshufhw => mapLanes (blockBits n) (shuffleWords .high control) x
  | .pshufd | .vpermilps => shuffleGroups 32 4 control x x
  | .vpermilpd => shuffleGroups 64 2 control x x
  | .vpermq | .vpermpd => shuffleGroups 64 4 control x x

/-- Four bits of `control` per block: a block of either source, or zero. -/
def chooseBlocks (control : Byte) (a b : Bits 256) : Bits 256 :=
  Bits.ofLanes 256 128 fun i =>
    if control.bit (4 * i + 3) then 0#128 else Bits.lane (b ++ a) 128 (control.field (4 * i) 2)

def blendLanes (w : Nat) (takeRight : Nat → Bool) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => Bits.lane (if takeRight i then b else a) w i

def laneSign (w : Nat) (x : Bits n) (i : Nat) : Bool := Bits.msb (x.lane w i)

/-- Indices wrap at the size of the table. -/
