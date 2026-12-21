







































      imm8 (byte (16 * g.places.toNat + 8 * flag (suppresses g.inexact)) + modeByte g.mode)]
      require (g.mode == some .nearest && suppresses g.inexact)]
    (charBit c.char + aggregationBits c.aggregation + polarityBits c.polarity + outputBit c.output))
    16 * flag (less != signals q.kind)
    imm8 (byte (predicateCode q))]
    join [if g.places == 0#4 then blank else encoding .evex,
    join [imm8 (byte (16 * g.places.toNat)),
    join [needing .notMmx, encoding .evex, length l, masking k, vvvvVec dst, vecSource src]
    seg := some a.seg, rm := some (.mem (.regs a.base a.stride) a.disp true) }
  flag bit0 + 2 * flag bit1 + 4 * flag q.greater + 8 * flag flipped +
  imm8 (byte
  imm8 (byte (intervalBits interval + signBit sign + negativesBit negatives))
  imm8 (byte (rangeBits o + rangeSignBits sign + nanBit rule))
  join [if predicateCode q <ᵇ 8 then blank else needing (.notEncoding .legacy),
  let bit0 := q.equal == q.greater
  let bit1 := bit0 != less
  let flipped := q.unordered != ((bit0 && bit1) != q.greater)
  let less := q.less != q.greater
  vector p code [evexWhen .avx10v2 .w0 (.full 2)] (needing .noRounding :: parts)
  { addressSize a.addressSize with
  | .above => imm8 6#8
  | .aboveOrEqual => imm8 5#8
  | .allowed => 0
  | .always => imm8 7#8
  | .always => imm8 7#8
  | .aroundOne => 3
  | .b16 => 1
  | .b32, .double => ignoredEr
  | .b8 => 0
  | .below => imm8 1#8
  | .belowOrEqual => imm8 2#8
  | .bfloat16, g =>
  | .cleared => 4
  | .equal => imm8 0#8
  | .equal => imm8 0#8
  | .equalAny => 0
  | .equalEach => 8
  | .equalOrdered => 12
  | .evex k => join [encoding .evex, mask k]
  | .evex l .none dst src => join [encoding .evex, length l, vvvvVec dst, vecSource src]
  | .evex l k dst src =>
  | .first => imm8 0#8
  | .firstIndex | .bitMask => 0
  | .fourth => imm8 3#8
  | .greater => imm8 6#8
  | .greaterOrEqual => imm8 5#8
  | .halfToOne => 2
  | .halfToTwo => 1
  | .imm _ => impossible
  | .invalid => 8
  | .kept => 0
  | .lastIndex | .charMask => 0x40
  | .left => 0
  | .legacy => join [encoding .legacy]
  | .legacy dst => join [encoding .legacy, vecRm dst]
  | .legacy dst => join [needing .notMmx, encoding .legacy, vecRm dst]
  | .less => imm8 1#8
  | .lessOrEqual => imm8 2#8
  | .maskedNegative => 0x30
  | .max => 1
  | .maxAbs => 3
  | .min => 0
  | .minAbs => 2
  | .mmx dst => join [needing .mmx, mmxRm dst]
  | .nan => 0
  | .negative => 0x10
  | .negative => 12
  | .never => imm8 3#8
  | .never => imm8 3#8
  | .notEqual => imm8 4#8
  | .notEqual => imm8 4#8
  | .number => 16
  | .oneToTwo => 0
  | .positive => 0
  | .positive => 8
  | .quiet => false
  | .ranges .signed => 6
  | .ranges .unsigned => 4
  | .reg (.low r) => join [vvvvGpr r, require (r.number <ᵇ 16)]
  | .reported => false
  | .second => imm8 1#8
  | .selected => 4
  | .signaling => true
  | .suppressed => true
  | .third => imm8 2#8
  | .vex => join [encoding .vex]
  | .vex l dst src => join [encoding .vex, vexLength l, vvvvVec dst, vecRm src]
  | .vex l dst src => join [needing .notMmx, encoding .vex, vexLength l, vvvvVec dst, vecRm src]
  | _ => impossible
  | _ => impossible
  | _ => impossible
  | _, _ => er
  | _, g =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Writers that only a few vector, mask and tile instructions use. -/
/-- The immediate. The opcode, not this byte, says whether lengths are explicit and whether the
/-- Undoes `FloatPredicate.ofByte`. -/
@[expose] public section
def aggregationBits : Aggregation → Nat
def bf16Sae : Rounding → Operands := noEr
def bfloat16Op (p : MandatoryPrefix) (code : Nat) (parts : List Operands) : List Form :=
def charBit : Size16Down → Nat
def evexTileRm : TReg → Operands := tileRm
def floatPredicate (q : FloatPredicate) : Operands :=
def fromGprRounding : Size32Up → IeeePrecision → Rounding → Operands
def getmantOp (interval : Interval) (sign : SignKept) (negatives : Negatives) : Operands :=
def grid : Precision → RoundGrid → Operands
def imm6 (v : Bits 6) : Operands := imm8 (v.zext 8)
def intervalBits : Interval → Nat
def maskPair (pair : Bits 2) : Operands := inReg (.plain (2 * pair.toNat))
def minmaxOp (o : RangeOp) (sign : RangeSign) (rule : NanRule) : Operands :=
def nanBit : NanRule → Nat
def neededMask (k : Writemask) : Operands := mergeMask (some k)
def negativesBit : Negatives → Nat
def outputBit : StrOutput → Nat
def polarityBits : Polarity → Nat
def predicateCode (q : FloatPredicate) : Nat :=
def rangeBits : RangeOp → Nat
def rangeOp (o : RangeOp) (sign : RangeSign) : Operands := minmaxOp o sign .nan
def rangeSignBits : RangeSign → Nat
def rowInImm : RegImm .b32 → Operands := immSource (narrowed 8)
def rowInReg : RegImm .b32 → Operands
def scalarForm (mask : α → Operands) : ScalarForm α → Operands
def sha1Stage : Sha1Stage → Operands
def shifted : Shifted → Operands
def shiftedUnmasked : Shifted → Operands
def signals : CompareKind → Bool
def signBit : SignKept → Nat
def signedPredicate : IntPredicate → Operands
def strControl (c : StrCompare) : Operands :=
def suppresses : Inexact → Bool
def tileAddress (a : TileAddress) : Operands :=
def tileReg (t : TReg) : Operands := inReg (.plain t.number.toNat)
def tileRm (t : TReg) : Operands := inRm (.plain t.number.toNat)
def unsignedPredicate : IntPredicate → Operands
def vvvvTile (t : TReg) : Operands := inVvvv (.plain t.number.toNat)
end X86.Encode
module
namespace X86.Encode
open Insn Decode
public import X86.Decode.SimdField
public import X86.Encode.Field
public import X86.Syntax.LaneSize
result is an index or a mask. -/
variable {α : Type}
