






































           inexact := if b.bit 3 then .suppressed else .reported }
           mode := modeIn b
         aggregation := byTwoBits c 2 .equalAny (.ranges sign) .equalEach .equalOrdered
         length := length
         output := if c.bit 6 then ifSet else ifClear }
         polarity := byTwoBits c 4 .positive .negative .positive .maskedNegative
      (do return .evex (← length) (← masking) (← vvvvVec) (← vecSource))
    (build : RangeOp → RangeSign → NanRule → FloatBinaryOp) : DecodeM FloatBinaryOp := do
    (byTwoBits b 2 .left .selected .positive .negative)
    (do return .evex (← length) .none (← vvvvVec) (← vecSource))
    (if b.bit 2 then .cleared else .kept) (if b.bit 3 then .invalid else .allowed))
    (if b.bit 4 then .number else .nan))
    byEncoding (do return .legacy (← vecRm)) (do return .vex (← vexLength) (← vvvvVec) (← vecRm))
    kind := if less != k.bit 4 then .signaling else .quiet }
    let b ← controlByte .roundImmediate (if scales then 8 else 4)
    let scales := (← head).encoding == .evex
    pure (.fromGprStatic sign sz dst mode (← vecReg) (← vvvvVec) (← vectorGpr))
    pure (.ofByte ((← controlByte .cmppsImmediate 3) &&& 7#8))
    pure { places := if scales then b.slice 4 4 else 0#4
    unordered := (k.bit 0 && k.bit 1) != (k.bit 2 != k.bit 3)
  byEncoding (do return .legacy (← vecRm)) (do return .vex (← vexLength) (← vvvvVec) (← vecRm))
  byEncoding (pure .legacy) (pure .vex) (do return .evex (← mask))
  else
  else do pure (.ofByte (← controlByte .cmppsImmediate 5))
  if (← head).encoding == .legacy then do
  if ← isMmx then do pure (.mmx (← mmxRm))
  intPredicate [.equal, .below, .belowOrEqual, .never, .notEqual, .aboveOrEqual, .above]
  intPredicate [.equal, .less, .lessOrEqual, .never, .notEqual, .greaterOrEqual, .greater]
  let a ← mem
  let b ← controlByte .vgetmantImmediate 4
  let b ← controlByte d used
  let c ← imm8
  let dst ← maskReg
  let less := k.bit 0 != k.bit 1
  let r ← vvvvGpr
  let sign := if c.bit 1 then Sign.signed else .unsigned
  let src ← belowEight (registerOnly do return (← rmNumber) % 16)
  let sz ← opSize32or64
  match a.origin with
  match ← fromGprRounding sz dst with
  match ← sae with
  mayRejectUnless .bf16TruncationQuiet (!(← hasEmbeddedRounding))
  mayRejectUnless .tileRowField ((← head).x == 0)
  mayRejectUnless .tileRowHighRegister ((← head).v4 == 0)
  pure (.getmant (byTwoBits b 0 .oneToTwo .halfToTwo .halfToOne .aroundOne)
  pure (.reg (.low r))
  pure (build (byTwoBits b 0 .min .max .minAbs .maxAbs)
  pure (byTwoBits (← imm8) 0 .first .second .third .fourth)
  pure (tests.getD ((← controlByte .vpcmpImmediate 3).field 0 3) .always)
  pure { char := if c.bit 0 then .b16 else .b8
  pure ⟨src⟩
  regOrMem (do return .copy dst (← maskRm)) (.fromMem dst)
  require (rmOf (← modrm) == 4)
  sae
  { less := less != k.bit 2, equal := k.bit 0 == k.bit 2, greater := k.bit 2
  | .b32, .double => ignoredEr
  | .bfloat16 => do return ⟨(← imm8).slice 4 4, some .nearest, .suppressed⟩
  | .regs base stride => pure ⟨a.seg, base, stride, a.disp, a.addressSize⟩
  | .rip => invalid
  | .sae => do return .vcvtps2phSae (← masking) (← vecRm) (← vecReg) (modeIn (← imm8))
  | .static mode => do
  | _ => do
  | _ => do return .fromGpr sign sz dst (← mergeInto gprMem)
  | _ => do return .vcvtps2ph (← vecDest) (modeIn (← imm8))
  | _, _ => er
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Readers that only a few vector, mask and tile instructions use. -/
/-- `tests` are the predicates for immediates 0 to 6; 7 is always true. -/
/-- AVX10.2 8.1 calls the length bits both ignored and reserved. -/
/-- Bits 1:0 give equal, less, at most, or unordered. Bit 2 negates that, bit 3 flips the
/-- ISE 3.6 rejects registers above 15, and APX 3.1.2.3.3 allows them. -/
/-- No manual says whether EVEX's `x` bit extends a tile number. -/
/-- ROUND reserves the high four bits, and BF16 ignores the low four. -/
/-- SSE has only the first eight predicates. -/
/-- The control byte. SDM 2B 4.1. -/
/-- The index register of a SIB address is the stride. -/
/-- Truncation of BF16 may accept {sae}, though AVX10.2 12.1 lists no such form. -/
@[expose] public section
answer for unordered operands, and bit 4 flips the test. SDM 2 CMPPD. -/
def bf16Sae : DecodeM Rounding := do
def checkComxLength : DecodeM Unit := do mayRejectUnless .comxLength ((← head).ll == 0#2)
def convertFromGpr (sign : Sign) (dst : IeeePrecision) : DecodeM SimdConvert := do
def convertToHalves : DecodeM SimdConvert := do
def evexTileRm : DecodeM TReg := do
def floatPredicate : DecodeM FloatPredicate := do
def fromGprRounding : Size32Up → IeeePrecision → DecodeM Rounding
def getmantOp : DecodeM FloatUnaryOp := do
def gprToMask : DecodeM MaskMove := do return .fromGpr (← maskReg) (← gpr (registerOnly rmNumber))
def grid : Precision → DecodeM RoundGrid
def halfAt (control : Byte) (i : Nat) : Half := if control.bit i then .high else .low
def imm6 : DecodeM (Bits 6) := do return Bits.zext 6 (← imm8)
def Insn.FloatPredicate.ofByte (k : Byte) : FloatPredicate :=
def intoMask : DecodeM MaskMove := do
def intPredicate (tests : List IntPredicate) : DecodeM IntPredicate := do
def maskPair : DecodeM (Bits 2) := do return (← maskReg).number.slice 1 2
def minmaxOp : DecodeM FloatBinaryOp := selection .minmaxImmediate 5 .minmax
def neededMask : DecodeM Writemask := do orInvalid (← mergeMask)
def rangeOp : DecodeM FloatBinaryOp := selection .rangeImmediate 4 fun o sign _ => .range o sign
def rowInImm : DecodeM (RegImm .b32) := immSource do return Bits.zext 32 (← imm8)
def rowInReg : DecodeM (RegImm .b32) := do
def scalarForm (mask : DecodeM α) : DecodeM (ScalarForm α) :=
def selection (d : Choice) (used : Nat)
def sha1Stage : DecodeM Sha1Stage := do
def shifted : DecodeM Shifted := do
def shiftedUnmasked : DecodeM Shifted :=
def signedPredicate : DecodeM IntPredicate :=
def strControl (length : StrLength) (ifClear ifSet : StrOutput) : DecodeM StrCompare := do
def tileAddress : DecodeM TileAddress := do
def tileReg : DecodeM TReg := do return ⟨← maskOrTileReg⟩
def tileRm : DecodeM TReg := do return ⟨← belowEight (registerOnly rmNumber)⟩
def unsignedPredicate : DecodeM IntPredicate :=
def vvvvTile : DecodeM TReg := do return ⟨← belowEight vvvvNumber⟩
end Decode
end X86
module
namespace Decode
namespace X86
open Insn DecodeM Field
public import X86.Decode.Field
public import X86.Syntax.Simd
variable {α : Type}
