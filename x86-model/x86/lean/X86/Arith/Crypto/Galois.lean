-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Aes

/-! CRC-32C and affine maps on bytes. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

/-- One update of CRC-32C, RFC 3720 12.1, with no first or last complement. The lowest bit of each
operand is its leading coefficient. -/
def crc32c (crc : Bits 32) (input : Bits n) : Bits 32 :=
  let message := reverseLanes 1 (Bits.zext (n + 32) crc ^^^ Bits.zext (n + 32) input)
