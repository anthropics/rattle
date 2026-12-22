


















  (rotateRight 8 word ^^^ Bits.zext 32 roundConstant) ++ word
  Bits.ofLanes 128 8 fun i => x.lane 8 ((i + 4 * (i % 4 * step)) % 16)
  let word := subBytes (x.lane 32 1)
  mapLanes 8 (fun b => inverse (xorLeftRotations [1, 3, 6] (b ^^^ 0x63#8))) x
  mapLanes 8 (fun b => xorLeftRotations [0, 1, 2, 3, 4] (inverse b) ^^^ 0x63#8) x
  xorAll (row.zipIdx.map fun c => mapLanes 8 (mul c.1) (rotateRight (8 * c.2) column))
  | .aesdec => invMixColumns (invShiftRows (invSubBytes state))
  | .aesdeclast => invShiftRows (invSubBytes state)
  | .aesenc => mixColumns (shiftRows (subBytes state))
  | .aesenclast => shiftRows (subBytes state)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! AES, FIPS 197. The state is a 4 by 4 matrix of bytes; each 32-bit lane is a column. -/
/-- A round before its key is added. Decryption is the equivalent inverse cipher, FIPS 197 5.3.5. -/
/-- Bytes are polynomials modulo `x ^ 8 + x ^ 4 + x ^ 3 + x + 1`. -/
/-- Multiply by the circulant matrix with the given first row. -/
/-- Row `r` turns left by `r * step` columns. -/
/-- The rotations and the constant are the affine map of FIPS 197 5.1.1. -/
/-- The upper word substituted, and above it that word rotated, xor the round constant. -/
@[expose] public section
def AesRound.apply (state : Bits 128) : AesRound → Bits 128
def circulant (row : List Byte) (column : Bits 32) : Bits 32 :=
def inverse (a : Byte) : Byte := Polynomial.inverse modulus a
def invMixColumns (x : Bits 128) : Bits 128 := mapLanes 32 (circulant [14#8, 11#8, 13#8, 9#8]) x
def invShiftRows (x : Bits 128) : Bits 128 := turnRows 3 x
def invSubBytes (x : Bits n) : Bits n :=
def keyWords (roundConstant : Byte) (x : Bits 64) : Bits 64 :=
def mixColumns (x : Bits 128) : Bits 128 := mapLanes 32 (circulant [2#8, 3#8, 1#8, 1#8]) x
def modulus : Byte := 0x1B#8
def mul (a b : Byte) : Byte := Polynomial.mulReduce modulus a b
def shiftRows (x : Bits 128) : Bits 128 := turnRows 1 x
def subBytes (x : Bits n) : Bits n :=
def turnRows (step : Nat) (x : Bits 128) : Bits 128 :=
end Aes
end X86.Insn
module
namespace Aes
namespace X86.Insn
open Aes in
public import X86.Arith.Crypto.Polynomial
public import X86.Syntax.Simd
variable {n : Nat}
