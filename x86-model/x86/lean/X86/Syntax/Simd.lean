-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.General

/-! Instructions on vector, mask and tile registers. -/

@[expose] public section
namespace X86.Insn

/-! ## What lanes hold -/

/-- The width of a lane and, from 32 bits, whether the mnemonic names integers (VMOVDQA32) or floats
(MOVAPS). Both give the same result. -/
inductive Lane | b8 | b16 | b32 | b64 | single | double

inductive Lane32Up | b32 | b64 | single | double

/-- Integers or floats, as in `Lane`, where the width is fixed. -/
inductive Domain | int | float

inductive SsePrecision | single | double

/-! ## Vector moves, widening and narrowing, gathers and scatters -/

/-- A narrow and a wide lane: byte, word, doubleword or quadword. -/
inductive Widths | bw | bd | bq | wd | wq | dq

inductive Narrowing
  | truncate
  | saturate (sign : Sign)

inductive SimdMove
  /-- With `movStore`: MOVAPS, MOVUPS, MOVDQA, MOVDQU and their variants. -/
  | mov (alignment : Alignment) (lane : Lane) (form : VecForm Masking) (dst : VReg) (src : VecMem)
  | movStore (alignment : Alignment) (lane : Lane) (form : VecForm (Option Writemask))
      (dst : Address) (src : VReg)
  | lddqu (form : VecForm Empty) (dst : VReg) (src : Address)
  | vmovrs (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : Address)
  | movntdq (form : VecForm Unit) (dst : Address) (src : VReg)
  /-- MOVNTPS and MOVNTPD. -/
  | movntp (precision : SsePrecision) (form : VecForm Unit) (dst : Address) (src : VReg)
  | movntdqa (form : VecForm Unit) (dst : VReg) (src : Address)
  /-- MOVNTSS and MOVNTSD. -/
  | movntScalar (lane : Size32Up) (dst : Address) (src : VReg)
  /-- With `movToInt`: VMOVW, MOVD and MOVQ. A vector destination's other lanes become zero. -/
  | movFromInt (encoding : Encoding) (lane : Size16Up) (dst : VReg) (src : GprMem)
  | movToInt (encoding : Encoding) (lane : Size16Up) (dst : GprMem) (src : VReg)
  /-- VMOVW, VMOVD and MOVQ between vector registers. -/
  | movLowest (encoding : Encoding) (lane : Size16Up) (dst src : VReg)
  /-- With `movScalarLoad` and `movScalarStore`: VMOVSH, MOVSS and MOVSD. -/
  | movScalar (lane : Size16Up) (operands : Merged Masking VReg)
  /-- The other lanes become zero. -/
  | movScalarLoad (lane : Size16Up) (form : ScalarForm Masking) (dst : VReg) (src : Address)
  | movScalarStore (lane : Size16Up) (form : ScalarForm (Option Writemask)) (dst : Address)
      (src : VReg)
  /-- With `movHalfStore`: MOVLPS, MOVHPS, MOVLPD and MOVHPD. MOVHLPS and MOVLHPS read the other
  half of a register. -/
  | movHalf (precision : SsePrecision) (half : Half) (operands : Merged Unit VecMem)
  | movHalfStore (precision : SsePrecision) (half : Half) (encoding : Encoding) (dst : Address)
      (src : VReg)
  | movddup (operands : Unary VecMem)
  /-- MOVSLDUP and MOVSHDUP. -/
  | duplicateHalf (half : Half) (operands : Unary VecMem)
  | pinsr (lane : Size) (operands : Merged Unit GprMem) (index : Bits 8)
  | pextr (encoding : Encoding) (lane : Size) (dst : GprMem) (src : VReg) (index : Bits 8)
  | extractps (encoding : Encoding) (dst : GprMem) (src : VReg) (index : Bits 8)
  | insertps (operands : Merged Unit VecMem) (srcIndex dstIndex : Bits 2) (zeroed : Bits 4)
  /-- VINSERTF128, VINSERTI32X4 and the like. -/
  | vinsert (lane : Lane32Up) (block : VexLength) (operands : Packed VecMem) (index : Bits 8)
  /-- VEXTRACTF128, VEXTRACTI32X4 and the like. -/
  | vextract (lane : Lane32Up) (block : VexLength) (operands : VecDest) (index : Bits 8)
  /-- EXTRQ and INSERTQ move a bit field within the low 64 bits. -/
  | extrq (dst control : VReg)
  | extrqImm (dst : VReg) (length index : Bits 6)
  | insertq (dst src : VReg)
  | insertqImm (dst src : VReg) (length index : Bits 6)
  /-- PMOVZX and PMOVSX. -/
  | widen (sign : Sign) (widths : Widths) (operands : Unary VecMem)
  /-- VPMOVQD, VPMOVSQD, VPMOVUSQD and the like. -/
  | narrow (narrowing : Narrowing) (widths : Widths) (operands : VecDest)
  /-- With `pmovmskb`: the sign bits of the lanes. -/
  | movmsk (lane : Size32Up) (form : VecForm Empty) (dst : Gpr) (src : VReg)
  | pmovmskb (form : VecForm Empty) (dst : Gpr) (src : VReg)
  /-- A non-temporal store, at the address in RDI, of the bytes whose sign bit is set in `mask`. -/
  | maskmovdqu (encoding : Encoding) (seg : Seg) (addressSize : Size16Up) (src mask : VReg)
  /-- With `vmaskmovStore`: VMASKMOV and VPMASKMOV. The sign bits of `mask` select the lanes. -/
  | vmaskmovLoad (lane : Lane32Up) (length : VexLength) (dst mask : VReg) (src : Address)
  | vmaskmovStore (lane : Lane32Up) (length : VexLength) (dst : Address) (mask src : VReg)
  | vgatherVex (lane : Lane32Up) (index : Size32Up) (length : VexLength) (dst : VReg)
      (src : Vsib) (mask : VReg)
  | vgather (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : VReg)
      (src : Vsib) (mask : Writemask)
  | vscatter (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : Vsib)
      (src : VReg) (mask : Writemask)

/-! ## MMX moves -/

inductive MmxMove
  /-- With `movToInt`: MOVD and MOVQ. -/
  | movFromInt (size : Size32Up) (dst : MReg) (src : GprMem)
  | movToInt (size : Size32Up) (dst : GprMem) (src : MReg)
  | movq (dst src : MReg)
  | movq2dq (dst : VReg) (src : MReg)
  | movdq2q (dst : MReg) (src : VReg)
  | movntq (dst : Address) (src : MReg)
  | pinsrw (dst : MReg) (src : GprMem) (index : Bits 8)
  | pextrw (dst : Gpr) (src : MReg) (index : Bits 8)
  | pmovmskb (dst : Gpr) (src : MReg)
  | maskmovq (seg : Seg) (addressSize : Size16Up) (src mask : MReg)

/-! ## Integer arithmetic and logic on lanes -/

inductive PackedOp
  | padd | psub | pand | pandn | por | pxor | pmull
  /-- The unsigned average, rounded up. -/
  | pavg
  | padds (sign : Sign)
  | psubs (sign : Sign)
  | pmin (sign : Sign)
  | pmax (sign : Sign)
  | pmulh (sign : Sign)
  /-- PMULHRSW: the rounded product of two fixed-point fractions. -/
  | pmulhrs
  /-- PMULDQ and PMULUDQ: the full product of the low halves. -/
  | pmuldq (sign : Sign)
  /-- PSIGN: the left lane times the sign of the right. -/
  | psign
  /-- Each lane has its own count. -/
  | shiftv (op : ShiftOp)

inductive LogicOp | and | andn | or | xor
inductive PackedUnaryOp | pabs | vplzcnt | vpopcnt | vbitrev
inductive PairwiseOp | phaddw | phaddd | phaddsw | phsubw | phsubd | phsubsw
inductive PmaddOp | pmaddwd | pmaddubsw
inductive SlidingSumOp | mpsadbw | vdbpsadbw
inductive Overflow | wrap | saturate
inductive BitSum | or | xor

/-- The operands of a shift by a constant. Only the EVEX form reads memory. -/
inductive Shifted
  | mmx (dst : MReg)
  | legacy (dst : VReg)
  | vex (length : VexLength) (dst src : VReg)
  | evex (length : Length) (masking : Masking) (dst : VReg) (src : VecSource)

inductive SimdInt
  | binary (op : PackedOp) (lane : Size) (operands : OrMmx (Packed VecSource))
  /-- ANDPS, ANDNPS, ORPS, XORPS and their PD forms. -/
  | floatLogic (op : LogicOp) (precision : SsePrecision) (operands : Packed VecSource)
  | unary (op : PackedUnaryOp) (lane : Size) (operands : OrMmx (Unary VecSource))
  /-- Combines neighbouring lanes of each source. -/
  | horizontal (op : PairwiseOp) (operands : OrMmx (Packed Empty))
  /-- One count for every lane, in the low 64 bits of the right source. -/
  | shift (op : PlainShift) (lane : Size16Up) (operands : OrMmx (Packed VecMem))
  | shiftImm (op : ShiftOp) (lane : Size16Up) (operands : Shifted) (count : Bits 8)
  /-- VPSHLDV and VPSHRDV: `dst` is shifted, `left` fills and `right` holds the counts. -/
  | doubleShift (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
  /-- VPSHLD and VPSHRD: `left` is shifted and `right` fills. -/
  | doubleShiftImm (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
      (count : Bits 8)
  /-- Each lane is the sum of two products of half-width elements. -/
  | pmadd (op : PmaddOp) (operands : OrMmx (Packed VecMem))
  | psadbw (operands : OrMmx Unmasked)
  /-- Sums of byte differences between a fixed and a sliding group of four. -/
  | slidingSum (op : SlidingSumOp) (operands : Packed VecMem) (control : Bits 8)
  /-- VPDPBUSD and its variants: dot products added to the 32-bit lanes of `dst`. -/
  | vpdp (element : Size16Down) (leftSign rightSign : Sign) (overflow : Overflow)
      (operands : Packed VecSource)
  | vpmadd52 (half : Half) (operands : Packed VecSource)
  /-- Multiply 16 by 16 bit matrices and add to `dst` in each 256 bits, with `sum` as addition. -/
  | vbmac (sum : BitSum) (operands : Unmasked)
  | vpternlog (lane : Size32Up) (operands : Packed VecSource) (table : Bits 8)
  | phminposuw (encoding : Encoding) (dst : VReg) (src : VecMem)

/-! ## Comparison of integer lanes and strings -/

/-- Less and greater compare signed lanes, below and above unsigned ones. Lanes overlap if a bit
is set in both. -/
inductive IntPredicate
  | equal | notEqual | less | lessOrEqual | greater | greaterOrEqual
  | below | belowOrEqual | above | aboveOrEqual | never | always | overlap | disjoint

inductive StrLength
  /-- Up to the first zero character. -/
  | implicit
  /-- The absolute value of RAX for the left string and RDX for the right, read at `size`. -/
  | explicit (size : Size32Up)

/-- How each position of the right string is tested against the left string. -/
inductive Aggregation
  | equalAny
  /-- The left string lists lower and upper bounds in turn. -/
  | ranges (sign : Sign)
  | equalEach
  | equalOrdered

/-- Negate no result, every result, or those inside the right string. -/
inductive Polarity | positive | negative | maskedNegative

/-- An index goes to ECX and a mask to XMM0. -/
inductive StrOutput | firstIndex | lastIndex | bitMask | charMask

structure StrCompare where
  char : Size16Down
  length : StrLength
  aggregation : Aggregation
  polarity : Polarity
  output : StrOutput

inductive SimdCompare
  /-- Here and in `pcmpgt` a lane becomes all ones or zero. -/
  | pcmpeq (lane : Size) (operands : OrMmx (Packed Empty))
  | pcmpgt (lane : Size) (operands : OrMmx (Packed Empty))
  /-- VPCMP, VPCMPU, VPTESTM, VPTESTNM, and VPCMPEQ and VPCMPGT in EVEX. -/
  | vpcmp (predicate : IntPredicate) (lane : Size) (operands : MaskOperands VecSource)
  | ptest (form : VecForm Empty) (left : VReg) (right : VecMem)
  | vtest (lane : Size32Up) (length : VexLength) (left : VReg) (right : VecMem)
  | vpconflict (lane : Size32Up) (operands : Unary VecSource)
  /-- Writes mask registers `2 * pair` and `2 * pair + 1`. -/
  | vp2intersect (lane : Size32Up) (length : Length) (pair : Bits 2) (left : VReg)
      (right : VecSource)
  /-- PCMPESTRI, PCMPESTRM, PCMPISTRI and PCMPISTRM. -/
  | pcmpstr (encoding : Encoding) (left : VReg) (right : VecMem) (control : StrCompare)

/-! ## Rearranging lanes -/

/-- PSHUFW is `pshuflw` on MMX. -/
inductive ShuffleOp | pshuflw | pshufhw | pshufd | vpermilps | vpermilpd | vpermq | vpermpd

inductive VpermOp | vperm | vpermi2 | vpermt2

inductive PackSize | wb | dw

/-- The sign bits of `selector` choose between the sources. In SSE it is XMM0. -/
inductive SignBlend
  | legacy (dst : VReg) (right : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem) (selector : VReg)

inductive SimdShuffle
  /-- `sign` is that of the results; the sources are signed. -/
  | pack (sign : Sign) (size : PackSize) (operands : OrMmx (Packed VecSource))
  | unpck (half : Half) (lane : Lane) (operands : OrMmx (Packed VecSource))
  | shuffle (op : ShuffleOp) (operands : OrMmx (Unary VecSource)) (control : Bits 8)
  /-- SHUFPS and SHUFPD. -/
  | shufp (lane : Size32Up) (operands : Packed VecSource) (control : Bits 8)
  /-- VSHUFF32X4, VSHUFI64X2 and the like. -/
  | vshuf (lane : Lane32Up) (operands : Packed VecSource) (control : Bits 8)
  /-- VPERM2F128 and VPERM2I128. -/
  | vperm2 (domain : Domain) (dst left : VReg) (right : VecMem) (control : Bits 8)
  | pshufb (operands : OrMmx (Packed VecMem))
  /-- VPERMILPS and VPERMILPD with a vector of indices. -/
  | vpermil (lane : Size32Up) (operands : Packed VecSource)
  /-- A vector of indices into one or two whole vectors. -/
  | vperm (op : VpermOp) (lane : Lane) (operands : Packed VecSource)
  | vpmultishiftqb (operands : Packed VecSource)
  | vpshufbitqmb (operands : MaskOperands VecMem)
  | palignr (operands : OrMmx (Packed VecMem)) (count : Bits 8)
  | valign (lane : Size32Up) (operands : Packed VecSource) (count : Bits 8)
  /-- PSLLDQ and PSRLDQ. -/
  | shiftBytes (direction : Direction) (operands : Shifted) (count : Bits 8)
  /-- PBLENDW, VPBLENDD, BLENDPS and BLENDPD. -/
  | blend (lane : Lane) (operands : Packed Empty) (control : Bits 8)
  | blendv (lane : Size) (operands : SignBlend)
  /-- The mask chooses between the sources. -/
  | vblendm (lane : Lane) (operands : Packed VecSource)
  | vbroadcast (lane : Lane) (operands : Unary VecMem)
  | vpbroadcastGpr (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : GprMem)
  | vbroadcast32x2 (domain : Domain) (length : Length) (masking : Masking) (dst : VReg)
      (src : VecMem)
  /-- VBROADCASTF128, VBROADCASTI32X4 and the like. -/
  | vbroadcastBlock (lane : Lane32Up) (block : VexLength) (form : VecForm Masking) (dst : VReg)
      (src : Address)
  | vcompress (lane : Lane) (operands : VecDest)
  | vexpand (lane : Lane) (length : Length) (masking : Masking) (dst : VReg) (src : VecMem)

/-! ## Mask registers -/

inductive MaskMove
  | copy (dst src : KReg)
  | fromGpr (dst : KReg) (src : Gpr)
  | toGpr (dst : Gpr) (src : KReg)
  | fromMem (dst : KReg) (src : Address)
  | toMem (dst : Address) (src : KReg)

inductive MaskOp | kadd | kand | kandn | kor | kxnor | kxor
