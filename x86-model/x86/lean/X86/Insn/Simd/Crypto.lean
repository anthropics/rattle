-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Aes
public import X86.Arith.Crypto.Sha
public import X86.Arith.Crypto.Sm
public import X86.Insn.Simd.VecOperand
public import X86.Arith.Crypto.Galois

/-! Cryptography. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- Each 128-bit block is computed on its own. -/
def Unmasked.runBlocks (v : Unmasked) (f : (left right : Bits 128) → Bits 128) : Sem Unit :=
  v.operands.run Shape.faultSuppression fun _ _ left right => zipLanes 128 f left right

def readShaSource (src : VecMem) : Sem (Bits 128) := do
  if ← quirk .shaAcceptsMisaligned then readUnaligned 128 src
  else readSource (.whole .legacy .v128 .b64) 128 src.source
