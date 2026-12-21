








  Bits.ofLanes 8 1 fun i => parityBit (matrix.lane 8 (7 - i) &&& x)
  let message := reverseLanes 1 (Bits.zext (n + 32) crc ^^^ Bits.zext (n + 32) input)
  mapLanes 8 (fun x => matrixTimes matrix (input.apply x) ^^^ constant) xs
  reverseLanes 1 (Polynomial.reduce 0x1EDC6F41#32 message)
  | .fieldInverse => Aes.inverse x
  | .plain => x
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! CRC-32C and affine maps on bytes. -/
/-- A bit matrix times a bit vector. Row `i` is byte `7 - i`. -/
/-- One update of CRC-32C, RFC 3720 12.1, with no first or last complement. The lowest bit of each
@[expose] public section
def AffineInput.apply (x : Byte) : AffineInput → Byte
def AffineInput.transform (input : AffineInput) (constant : Byte) (xs matrix : Bits 64) : Bits 64 :=
def crc32c (crc : Bits 32) (input : Bits n) : Bits 32 :=
def matrixTimes (matrix : Bits 64) (x : Byte) : Byte :=
def parityBit (x : Byte) : Bits 1 := Bits.ofNat 1 ((Bits.onePositions x).length % 2)
end X86.Insn
module
namespace X86.Insn
operand is its leading coefficient. -/
public import X86.Arith.Crypto.Aes
variable {n : Nat}
