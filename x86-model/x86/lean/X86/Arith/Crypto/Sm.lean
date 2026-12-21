-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Polynomial
public import X86.Syntax.Simd

/-! The SM3 hash, GB/T 32905-2016, and the SM4 cipher, GB/T 32907-2016. The first message word of
a register is in the lowest lane. -/

@[expose] public section
namespace X86.Insn

def Sm3.p0 (x : Bits 32) : Bits 32 := xorLeftRotations [0, 9, 17] x

def Sm3.p1 (x : Bits 32) : Bits 32 := xorLeftRotations [0, 15, 23] x

/-- Round `j` takes message words `j` and `j + 4`. -/
def Sm3.round (j : Nat) (s : HashState 32) (word later : Bits 32) : HashState 32 :=
  let early := j <ᵇ 16
  let constant := if early then 0x79CC4519#32 else 0x7A879D8A#32
  let ff := if early then s.a ^^^ s.b ^^^ s.c else majority s.a s.b s.c
  let gg := if early then s.e ^^^ s.f ^^^ s.g else selectBits s.e s.f s.g
  let turned := rotateLeft 12 s.a
  let ss1 := rotateLeft 7 (turned + s.e + rotateLeft j constant)
  let ss2 := ss1 ^^^ turned
  { a := ff + s.d + ss2 + (word ^^^ later), b := s.a, c := rotateLeft 9 s.b, d := s.c
    e := Sm3.p0 (gg + s.h + ss1 + word), f := s.e, g := rotateLeft 19 s.f, h := s.g }

/-- Rounds `j` and `j + 1`, on words `j`, `j + 1`, `j + 4` and `j + 5`. `before` is what `abef` was
two rounds earlier. -/
def Sm3.twoRounds (j : Nat) (before abef words : Bits 128) : Bits 128 :=
  let cd := mapLanes 32 (rotateLeft 9) (before.lane 64 1)
  let gh := mapLanes 32 (rotateLeft 19) (before.lane 64 0)
