-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Field
public import X86.Syntax.Simd

/-! Readers that only a few vector, mask and tile instructions use. -/

@[expose] public section
namespace X86

/-- Bits 1:0 give equal, less, at most, or unordered. Bit 2 negates that, bit 3 flips the
answer for unordered operands, and bit 4 flips the test. SDM 2 CMPPD. -/
def Insn.FloatPredicate.ofByte (k : Byte) : FloatPredicate :=
  let less := k.bit 0 != k.bit 1
  { less := less != k.bit 2, equal := k.bit 0 == k.bit 2, greater := k.bit 2
    unordered := (k.bit 0 && k.bit 1) != (k.bit 2 != k.bit 3)
    kind := if less != k.bit 4 then .signaling else .quiet }

namespace Decode
open Insn DecodeM Field

variable {α : Type}

def scalarForm (mask : DecodeM α) : DecodeM (ScalarForm α) :=
  byEncoding (pure .legacy) (pure .vex) (do return .evex (← mask))

def imm6 : DecodeM (Bits 6) := do return Bits.zext 6 (← imm8)

def neededMask : DecodeM Writemask := do orInvalid (← mergeMask)

def shifted : DecodeM Shifted := do
  if ← isMmx then do pure (.mmx (← mmxRm))
  else
    byEncoding (do return .legacy (← vecRm)) (do return .vex (← vexLength) (← vvvvVec) (← vecRm))
      (do return .evex (← length) (← masking) (← vvvvVec) (← vecSource))

/-- `tests` are the predicates for immediates 0 to 6; 7 is always true. -/
def intPredicate (tests : List IntPredicate) : DecodeM IntPredicate := do
  pure (tests.getD ((← controlByte .vpcmpImmediate 3).field 0 3) .always)

def signedPredicate : DecodeM IntPredicate :=
  intPredicate [.equal, .less, .lessOrEqual, .never, .notEqual, .greaterOrEqual, .greater]

def unsignedPredicate : DecodeM IntPredicate :=
  intPredicate [.equal, .below, .belowOrEqual, .never, .notEqual, .aboveOrEqual, .above]

def maskPair : DecodeM (Bits 2) := do return (← maskReg).number.slice 1 2

/-- The control byte. SDM 2B 4.1. -/
def strControl (length : StrLength) (ifClear ifSet : StrOutput) : DecodeM StrCompare := do
  let c ← imm8
  let sign := if c.bit 1 then Sign.signed else .unsigned
  pure { char := if c.bit 0 then .b16 else .b8
         length := length
         aggregation := byTwoBits c 2 .equalAny (.ranges sign) .equalEach .equalOrdered
         polarity := byTwoBits c 4 .positive .negative .positive .maskedNegative
         output := if c.bit 6 then ifSet else ifClear }

def shiftedUnmasked : DecodeM Shifted :=
  byEncoding (do return .legacy (← vecRm)) (do return .vex (← vexLength) (← vvvvVec) (← vecRm))
    (do return .evex (← length) .none (← vvvvVec) (← vecSource))

def gprToMask : DecodeM MaskMove := do return .fromGpr (← maskReg) (← gpr (registerOnly rmNumber))

def intoMask : DecodeM MaskMove := do
  let dst ← maskReg
  regOrMem (do return .copy dst (← maskRm)) (.fromMem dst)

/-- SSE has only the first eight predicates. -/
def floatPredicate : DecodeM FloatPredicate := do
  if (← head).encoding == .legacy then do
    pure (.ofByte ((← controlByte .cmppsImmediate 3) &&& 7#8))
  else do pure (.ofByte (← controlByte .cmppsImmediate 5))

/-- AVX10.2 8.1 calls the length bits both ignored and reserved. -/
def checkComxLength : DecodeM Unit := do mayRejectUnless .comxLength ((← head).ll == 0#2)

/-- ROUND reserves the high four bits, and BF16 ignores the low four. -/
def grid : Precision → DecodeM RoundGrid
