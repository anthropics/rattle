














    e := Sm3.p0 (gg + s.h + ss1 + word), f := s.e, g := rotateLeft 19 s.f, h := s.g }
    let x := old ^^^ right ^^^ mapLanes 32 (rotateLeft 7) left
    mapLanes 32 Sm3.p1 (old ^^^ right ^^^ mapLanes 32 (rotateLeft 15) (setLanes left [(3, 0#32)]))
    x ^^^ setLanes 0#128 [(3, Sm3.p1 (rotateLeft 15 (Bits.lane x 32 0)))]
  (Sm3.round (j + 1) middle (words.lane 32 1) (words.lane 32 3)).abef
  let cd := mapLanes 32 (rotateLeft 9) (before.lane 64 1)
  let constant := if early then 0x79CC4519#32 else 0x7A879D8A#32
  let early := j <ᵇ 16
  let ff := if early then s.a ^^^ s.b ^^^ s.c else majority s.a s.b s.c
  let gg := if early then s.e ^^^ s.f ^^^ s.g else selectBits s.e s.f s.g
  let gh := mapLanes 32 (rotateLeft 19) (before.lane 64 0)
  let middle := Sm3.round j start (words.lane 32 0) (words.lane 32 2)
  let mixed := window.lane 32 1 ^^^ window.lane 32 2 ^^^ window.lane 32 3 ^^^ input
  let ss1 := rotateLeft 7 (turned + s.e + rotateLeft j constant)
  let ss2 := ss1 ^^^ turned
  let start := HashState.ofRegisters 32 abef (cd ++ gh)
  let turned := rotateLeft 12 s.a
  window.lane 32 0 ^^^ xorLeftRotations op.rotations (mapLanes 8 Sm4.substitute mixed)
  { a := ff + s.d + ss2 + (word ^^^ later), b := s.a, c := rotateLeft 9 s.b, d := s.c
  | .key4 => [0, 13, 23]
  | .msg step => Sm3.schedule old left right step
  | .msg1 =>
  | .msg2 =>
  | .rnds2 pair => Sm3.twoRounds (2 * pair.toNat) old left right
  | .rnds4 => [0, 2, 10, 18, 24]
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The SM3 hash, GB/T 32905-2016, and the SM4 cipher, GB/T 32907-2016. The first message word of
/-- `x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 2 + 1`. -/
/-- Round `j` takes message words `j` and `j + 4`. -/
/-- Rounds `j` and `j + 1`, on words `j`, `j + 1`, `j + 4` and `j + 5`. `before` is what `abef` was
/-- The last new word depends on the first. `p1` is linear, so `msg2` can add that term later. -/
/-- The standard's table in algebraic form. Liu et al., Analysis of the SMS4 Block Cipher, 2007. -/
@[expose] public section
a register is in the lowest lane. -/
def Sm3.p0 (x : Bits 32) : Bits 32 := xorLeftRotations [0, 9, 17] x
def Sm3.p1 (x : Bits 32) : Bits 32 := xorLeftRotations [0, 15, 23] x
def Sm3.round (j : Nat) (s : HashState 32) (word later : Bits 32) : HashState 32 :=
def Sm3.schedule (old left right : Bits 128) : ScheduleStep → Bits 128
def Sm3.twoRounds (j : Nat) (before abef words : Bits 128) : Bits 128 :=
def Sm3Op.apply (old left right : Bits 128) : Sm3Op → Bits 128
def Sm4.affine (x : Byte) : Byte := xorLeftRotations [0, 1, 3, 6, 7] x ^^^ 0xD3#8
def Sm4.modulus : Byte := 0xF5#8
def Sm4.substitute (x : Byte) : Byte := Sm4.affine (Polynomial.inverse Sm4.modulus (Sm4.affine x))
def Sm4Op.rotations : Sm4Op → List Nat
def Sm4Op.round (op : Sm4Op) (window : Bits 128) (input : Bits 32) : Bits 32 :=
end X86.Insn
module
namespace X86.Insn
public import X86.Arith.Crypto.Polynomial
public import X86.Syntax.Simd
two rounds earlier. -/
