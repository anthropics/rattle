


















































































      (count : Bits 8)
      (dst : Address) (src : VReg)
      (dst : Gpr) (src : ScalarSource)
      (dst left : VReg) (src : GprMem)
      (mask : Option Writemask) (dst : KReg) (left : VReg) (right : FloatScalar)
      (operands : MaskOperands FloatSource)
      (operands : Merged Unit GprMem)
      (operands : Packed FloatSource)
      (operands : Packed FloatSource)
      (operands : Packed VecSource)
      (operands : Scalar FloatScalar)
      (right : VecSource)
      (src : Address)
      (src : Address)
      (src : FloatScalar)
      (src : VecMem)
      (src : VecMem) (classes : Bits 8)
      (src : VecSource) (classes : Bits 8)
      (src : VReg)
      (src : VReg)
      (src : VReg) (mask : Writemask)
      (src : Vsib) (mask : VReg)
      (src : Vsib) (mask : Writemask)
  (less equal greater unordered : Bool)
  /-- `classes` is a set of kinds of number to test for. -/
  /-- `sign` is that of the results; the sources are signed. -/
  /-- A lane is a pair of half-precision numbers, the real part first. -/
  /-- A non-temporal store, at the address in RDI, of the bytes whose sign bit is set in `mask`. -/
  /-- A vector of indices into one or two whole vectors. -/
  /-- Add the matrix product of `left` and `right` to `dst`. -/
  /-- ANDPS, ANDNPS, ORPS, XORPS and their PD forms. -/
  /-- As `fromGpr`, with the rounding mode fixed by the instruction. -/
  /-- Combines neighbouring lanes of each source. -/
  /-- COMIS and UCOMIS. -/
  /-- CVTPI2PS and CVTPI2PD. -/
  /-- CVTPS2PI and CVTPD2PI. -/
  /-- CVTSD2SI, VCVTSD2USI and the like. -/
  /-- CVTSI2SD, VCVTUSI2SD and the like. -/
  /-- DPPS and DPPD sum the selected products of each 128 bits into the selected lanes. -/
  /-- Each lane has its own count. -/
  /-- Each lane is the sum of two products of half-width elements. -/
  /-- EXTRQ and INSERTQ move a bit field within the low 64 bits. -/
  /-- GF2P8AFFINEQB and GF2P8AFFINEINVQB. -/
  /-- HADD and HSUB combine neighbouring lanes. -/
  /-- Here and in `pcmpgt` a lane becomes all ones or zero. -/
  /-- KADD, KAND, KANDN, KOR, KXNOR and KXOR. -/
  /-- MOVNTPS and MOVNTPD. -/
  /-- MOVNTSS and MOVNTSD. -/
  /-- MOVSLDUP and MOVSHDUP. -/
  /-- Multiply 16 by 16 bit matrices and add to `dst` in each 256 bits, with `sum` as addition. -/
  /-- MXCSR gives the mode if the instruction does not. -/
  /-- One count for every lane, in the low 64 bits of the right source. -/
  /-- PBLENDW, VPBLENDD, BLENDPS and BLENDPD. -/
  /-- PCMPESTRI, PCMPESTRM, PCMPISTRI and PCMPISTRM. -/
  /-- PMOVZX and PMOVSX. -/
  /-- PMULDQ and PMULUDQ: the full product of the low halves. -/
  /-- PMULHRSW: the rounded product of two fixed-point fractions. -/
  /-- PSIGN: the left lane times the sign of the right. -/
  /-- PSLLDQ and PSRLDQ. -/
  /-- ROUND and VRNDSCALE. -/
  /-- Rounds `2 * pair` and `2 * pair + 1`. -/
  /-- SHUFPS and SHUFPD. -/
  /-- Sums of byte differences between a fixed and a sliding group of four. -/
  /-- TCVTROWPS2PHH, TCVTROWPS2BF16L and the like. The other half of the element is zero. -/
  /-- TDPBF16PS and TDPFP16PS, on pairs of 16-bit floats. -/
  /-- TDPBF8PS, TDPBHF8PS, TDPHBF8PS and TDPHF8PS. -/
  /-- TDPBSSD, TDPBSUD, TDPBUSD and TDPBUUD. -/
  /-- The 512-bit form that reports no exception. -/
  /-- The absolute value of RAX for the left string and RDX for the right, read at `size`. -/
  /-- The estimates of AVX-512. -/
  /-- The left string lists lower and upper bounds in turn. -/
  /-- The low four bits of `row` number the row. -/
  /-- The mask chooses between the sources. -/
  /-- The message words are in XMM0. -/
  /-- The other lanes become zero. -/
  /-- The other lanes of `dst` are kept. -/
  /-- The real or imaginary part of a complex product. -/
  /-- The right lane is a table of results, and `raises` a set of exceptions, by class of the left
  /-- The single-precision estimates of SSE. -/
  /-- The unsigned average, rounded up. -/
  /-- TILELOADD, TILELOADDRS and their T1 forms. -/
  /-- Up to the first zero character. -/
  /-- VBROADCASTF128, VBROADCASTI32X4 and the like. -/
  /-- VCOMX and VUCOMX, which also report in SF and OF. -/
  /-- VCVT2PH2BF8 and the like. -/
  /-- VCVTBIASPH2BF8 and the like: bytes of the left source bias the rounding. -/
  /-- VCVTNEEPH2PS, VCVTNEOPH2PS, VBCSTNESH2PS and their BF16 versions. -/
  /-- VCVTPH2BF8, VCVTPH2HF8S and the like. -/
  /-- VCVTPS2IBS and the like: a saturated byte, zero-extended to the width of the source. -/
  /-- VCVTTPS2DQS and the like: truncated, then the nearest integer that fits, or zero for NaN. -/
  /-- VCVTTSD2SIS and the like. -/
  /-- VDPPHPS and VDPBF16PS. -/
  /-- VEXTRACTF128, VEXTRACTI32X4 and the like. -/
  /-- VINSERTF128, VINSERTI32X4 and the like. -/
  /-- VMOVW, VMOVD and MOVQ between vector registers. -/
  /-- VPCMP, VPCMPU, VPTESTM, VPTESTNM, and VPCMPEQ and VPCMPGT in EVEX. -/
  /-- VPDPBUSD and its variants: dot products added to the 32-bit lanes of `dst`. -/
  /-- VPERM2F128 and VPERM2I128. -/
  /-- VPERMILPS and VPERMILPD with a vector of indices. -/
  /-- VPMOVB2M to VPMOVQ2M. -/
  /-- VPMOVM2B to VPMOVM2Q. -/
  /-- VPMOVQD, VPMOVSQD, VPMOVUSQD and the like. -/
  /-- VPSHLD and VPSHRD: `left` is shifted and `right` fills. -/
  /-- VPSHLDV and VPSHRDV: `dst` is shifted, `left` fills and `right` holds the counts. -/
  /-- VSHUFF32X4, VSHUFI64X2 and the like. -/
  /-- What rounding to the grid removes. -/
  /-- With `movHalfStore`: MOVLPS, MOVHPS, MOVLPD and MOVHPD. MOVHLPS and MOVLHPS read the other
  /-- With `movScalarLoad` and `movScalarStore`: VMOVSH, MOVSS and MOVSD. -/
  /-- With `movStore`: MOVAPS, MOVUPS, MOVDQA, MOVDQU and their variants. -/
  /-- With `movToInt`: MOVD and MOVQ. -/
  /-- With `movToInt`: VMOVW, MOVD and MOVQ. A vector destination's other lanes become zero. -/
  /-- With `pmovmskb`: the sign bits of the lanes. -/
  /-- With `vmaskmovStore`: VMASKMOV and VPMASKMOV. The sign bits of `mask` select the lanes. -/
  /-- Writes mask registers `2 * pair` and `2 * pair + 1`. -/
  addressSize : Size16Up
  aggregation : Aggregation
  base : Option Gpr
  char : Size16Down
  disp : Bits 64
  half of a register. -/
  inexact : Inexact
  kind : CompareKind
  lane. -/
  length : StrLength
  mode : Option RoundMode
  output : StrOutput
  places : Bits 4
  polarity : Polarity
  seg : Seg
  stride : Option Index
  | addsub (precision : SsePrecision) (operands : Packed Empty)
  | aes (round : AesRound) (operands : Unmasked)
  | aesimc (encoding : Encoding) (dst : VReg) (src : VecMem)
  | aeskeygenassist (encoding : Encoding) (dst : VReg) (src : VecMem) (roundConstant : Bits 8)
  | below | belowOrEqual | above | aboveOrEqual | never | always | overlap | disjoint
  | biasedToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Packed VecSource)
  | binary (op : MaskOp) (size : Size) (dst left right : KReg)
  | binary (op : PackedOp) (lane : Size) (operands : OrMmx (Packed VecSource))
  | binaryPacked (op : FloatBinaryOp) (precision : Precision) (operands : Packed FloatSource)
  | binaryScalar (op : FloatBinaryOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | blend (lane : Lane) (operands : Packed Empty) (control : Bits 8)
  | blendv (lane : Size) (operands : SignBlend)
  | cmpPacked (predicate : FloatPredicate) (precision : SsePrecision) (operands : Packed Empty)
  | cmpPackedToMask (predicate : FloatPredicate) (precision : Precision)
  | cmpScalar (predicate : FloatPredicate) (precision : SsePrecision) (operands : Scalar Empty)
  | cmpScalarToMask (predicate : FloatPredicate) (precision : IeeePrecision)
  | comis (kind : CompareKind) (precision : Precision) (left : VReg) (right : ScalarSource)
  | complexPacked (op : ComplexOp) (operands : Packed FloatSource)
  | complexScalar (op : ComplexOp) (operands : Scalar FloatScalar)
  | copy (dst src : KReg)
  | dotPairs (format : Format16) (operands : Packed VecSource)
  | doubleShift (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
  | doubleShiftImm (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
  | dpp (precision : SsePrecision) (operands : Packed Empty) (products results : Bits 4)
  | duplicateHalf (half : Half) (operands : Unary VecMem)
  | equal | notEqual | less | lessOrEqual | greater | greaterOrEqual
  | equalAny
  | equalEach
  | equalOrdered
  | estimatePacked (op : EstimateOp) (operands : Unary Empty)
  | estimateScalar (op : EstimateOp) (operands : Scalar Empty)
  | evex (length : Length) (masking : Masking) (dst : VReg) (src : VecSource)
  | explicit (size : Size32Up)
  | extractps (encoding : Encoding) (dst : GprMem) (src : VReg) (index : Bits 8)
  | extrq (dst control : VReg)
  | extrqImm (dst : VReg) (length index : Bits 6)
  | fineEstimatePacked (op : EstimateOp) (precision : Precision) (operands : Unary VecSource)
  | fineEstimateScalar (op : EstimateOp) (precision : IeeePrecision) (operands : Scalar VecMem)
  | fixupimm (raises : Bits 8)
  | float (src dst : IeeePrecision)
  | floatLogic (op : LogicOp) (precision : SsePrecision) (operands : Packed VecSource)
  | fmaAlternating (op : AlternatingOp) (order : FmaOrder) (precision : IeeePrecision)
  | fmaPacked (op : FmaOp) (order : FmaOrder) (precision : Precision)
  | fmaScalar (op : FmaOp) (order : FmaOrder) (precision : IeeePrecision)
  | fp8 (left right : Format8)
  | fpclassPacked (precision : Precision) (length : Length) (mask : Option Writemask) (dst : KReg)
  | fpclassScalar (precision : IeeePrecision) (mask : Option Writemask) (dst : KReg)
  | fromGpr (dst : KReg) (src : Gpr)
  | fromGpr (sign : Sign) (size : Size32Up) (precision : IeeePrecision)
  | fromGprStatic (sign : Sign) (size : Size32Up) (precision : IeeePrecision) (mode : RoundMode)
  | fromInt (sign : Sign) (src : Size16Up) (dst : IeeePrecision)
  | fromMem (dst : KReg) (src : Address)
  | fromMmx (precision : SsePrecision) (dst : VReg) (src : MmxMem)
  | getexp
  | getmant (interval : Interval) (sign : SignKept) (negatives : Negatives)
  | gf2p8affine (input : AffineInput) (operands : Packed VecSource) (constant : Bits 8)
  | gf2p8mulb (operands : Packed VecMem)
  | halfPairToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Packed VecSource)
  | halfToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Unary VecSource)
  | horizontal (op : HorizontalOp) (precision : SsePrecision) (operands : Packed Empty)
  | horizontal (op : PairwiseOp) (operands : OrMmx (Packed Empty))
  | implicit
  | insertps (operands : Merged Unit VecMem) (srcIndex dstIndex : Bits 2) (zeroed : Bits 4)
  | insertq (dst src : VReg)
  | insertqImm (dst src : VReg) (length index : Bits 6)
  | int8 (left right : Sign)
  | kmov (size : Size) (operands : MaskMove)
  | knot (size : Size) (dst src : KReg)
  | kortest (size : Size) (left right : KReg)
  | kshift (direction : Direction) (size : Size) (dst src : KReg) (count : Bits 8)
  | ktest (size : Size) (left right : KReg)
  | kunpck (half : Size32Down) (dst high low : KReg)
  | lddqu (form : VecForm Empty) (dst : VReg) (src : Address)
  | ldtilecfg (src : Address)
  | legacy (dst : VReg)
  | legacy (dst : VReg) (right : VecMem)
  | loadSingles (format : Format16) (elements : Elements) (length : VexLength) (dst : VReg)
  | maskmovdqu (encoding : Encoding) (seg : Seg) (addressSize : Size16Up) (src mask : VReg)
  | maskmovq (seg : Seg) (addressSize : Size16Up) (src mask : MReg)
  | maskToLanes (lane : Size) (length : Length) (dst : VReg) (src : KReg)
  | minmax (op : RangeOp) (sign : RangeSign) (rule : NanRule)
  | mmx (dst : MReg)
  | mov (alignment : Alignment) (lane : Lane) (form : VecForm Masking) (dst : VReg) (src : VecMem)
  | movddup (operands : Unary VecMem)
  | movdq2q (dst : MReg) (src : VReg)
  | movFromInt (encoding : Encoding) (lane : Size16Up) (dst : VReg) (src : GprMem)
  | movFromInt (size : Size32Up) (dst : MReg) (src : GprMem)
  | movHalf (precision : SsePrecision) (half : Half) (operands : Merged Unit VecMem)
  | movHalfStore (precision : SsePrecision) (half : Half) (encoding : Encoding) (dst : Address)
  | movLowest (encoding : Encoding) (lane : Size16Up) (dst src : VReg)
  | movmsk (lane : Size32Up) (form : VecForm Empty) (dst : Gpr) (src : VReg)
  | movntdq (form : VecForm Unit) (dst : Address) (src : VReg)
  | movntdqa (form : VecForm Unit) (dst : VReg) (src : Address)
  | movntp (precision : SsePrecision) (form : VecForm Unit) (dst : Address) (src : VReg)
  | movntq (dst : Address) (src : MReg)
  | movntScalar (lane : Size32Up) (dst : Address) (src : VReg)
  | movq (dst src : MReg)
  | movq2dq (dst : VReg) (src : MReg)
  | movScalar (lane : Size16Up) (operands : Merged Masking VReg)
  | movScalarLoad (lane : Size16Up) (form : ScalarForm Masking) (dst : VReg) (src : Address)
  | movScalarStore (lane : Size16Up) (form : ScalarForm (Option Writemask)) (dst : Address)
  | movStore (alignment : Alignment) (lane : Lane) (form : VecForm (Option Writemask))
  | movToInt (encoding : Encoding) (lane : Size16Up) (dst : GprMem) (src : VReg)
  | movToInt (size : Size32Up) (dst : GprMem) (src : MReg)
  | msg (step : ScheduleStep)
  | multiplyAdd (product : TileProduct) (dst left right : TReg)
  | narrow (narrowing : Narrowing) (widths : Widths) (operands : VecDest)
  | pack (sign : Sign) (size : PackSize) (operands : OrMmx (Packed VecSource))
  | packed (conversion : Conversion) (operands : Unary FloatSource)
  | packed (op : FloatOp) (precision : Precision) (operands : Packed FloatSource)
  | padd | psub | pand | pandn | por | pxor | pmull
  | padds (sign : Sign)
  | palignr (operands : OrMmx (Packed VecMem)) (count : Bits 8)
  | pavg
  | pclmulqdq (operands : Unmasked) (leftHalf rightHalf : Half)
  | pcmpeq (lane : Size) (operands : OrMmx (Packed Empty))
  | pcmpgt (lane : Size) (operands : OrMmx (Packed Empty))
  | pcmpstr (encoding : Encoding) (left : VReg) (right : VecMem) (control : StrCompare)
  | pextr (encoding : Encoding) (lane : Size) (dst : GprMem) (src : VReg) (index : Bits 8)
  | pextrw (dst : Gpr) (src : MReg) (index : Bits 8)
  | phminposuw (encoding : Encoding) (dst : VReg) (src : VecMem)
  | pinsr (lane : Size) (operands : Merged Unit GprMem) (index : Bits 8)
  | pinsrw (dst : MReg) (src : GprMem) (index : Bits 8)
  | pmadd (op : PmaddOp) (operands : OrMmx (Packed VecMem))
  | pmax (sign : Sign)
  | pmin (sign : Sign)
  | pmovmskb (dst : Gpr) (src : MReg)
  | pmovmskb (form : VecForm Empty) (dst : Gpr) (src : VReg)
  | pmuldq (sign : Sign)
  | pmulh (sign : Sign)
  | pmulhrs
  | psadbw (operands : OrMmx Unmasked)
  | pshufb (operands : OrMmx (Packed VecMem))
  | psign
  | psubs (sign : Sign)
  | ptest (form : VecForm Empty) (left : VReg) (right : VecMem)
  | range (op : RangeOp) (sign : RangeSign)
  | ranges (sign : Sign)
  | reduce (grid : RoundGrid)
  | rnds2 (pair : Bits 5)
  | round (grid : RoundGrid)
  | rowToVector (conversion : RowConversion) (dst : VReg) (src : TReg) (row : RegImm .b32)
  | saturate (sign : Sign)
  | scalar (op : FloatOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | scalar (src dst : IeeePrecision) (operands : Scalar FloatScalar)
  | scalef
  | sha (op : ShaOp) (dst : VReg) (src : VecMem)
  | sha1msg (step : ScheduleStep)
  | sha1nexte
  | sha1rnds4 (stage : Sha1Stage)
  | sha256msg (step : ScheduleStep)
  | sha256rnds2
  | sha512msg (step : ScheduleStep) (dst src : VReg)
  | sha512rnds2 (dst left right : VReg)
  | shift (op : PlainShift) (lane : Size16Up) (operands : OrMmx (Packed VecMem))
  | shiftBytes (direction : Direction) (operands : Shifted) (count : Bits 8)
  | shiftImm (op : ShiftOp) (lane : Size16Up) (operands : Shifted) (count : Bits 8)
  | shiftv (op : ShiftOp)
  | shuffle (op : ShuffleOp) (operands : OrMmx (Unary VecSource)) (control : Bits 8)
  | shufp (lane : Size32Up) (operands : Packed VecSource) (control : Bits 8)
  | signsToMask (lane : Size) (length : Length) (dst : KReg) (src : VReg)
  | slidingSum (op : SlidingSumOp) (operands : Packed VecMem) (control : Bits 8)
  | sm3 (op : Sm3Op) (dst left : VReg) (right : VecMem)
  | sm4 (op : Sm4Op) (operands : Unmasked)
  | sqrtPacked (precision : Precision) (operands : Unary FloatSource)
  | sqrtScalar (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | sttilecfg (dst : Address)
  | tcmmrlfp16ps | tcmmimfp16ps
  | tcvtrowps2 (format : Format16) (half : Half)
  | tdpbf16ps | tdpfp16ps
  | tileloadd (hint : TileHint) (dst : TReg) (src : TileAddress)
  | tilemovrow | tcvtrowd2ps
  | tilerelease
  | tilestored (dst : TileAddress) (src : TReg)
  | tilezero (dst : TReg)
  | toByte (fraction : Fraction) (src : Precision) (sign : Sign)
  | toGpr (dst : Gpr) (src : KReg)
  | toGpr (fraction : Fraction) (precision : IeeePrecision) (sign : Sign) (size : Size32Up)
  | toGprSaturated (precision : SsePrecision) (sign : Sign) (size : Size32Up) (dst : Gpr)
  | toInt (fraction : Fraction) (src : IeeePrecision) (sign : Sign) (dst : Size16Up)
  | toMem (dst : Address) (src : KReg)
  | toMmx (fraction : Fraction) (precision : SsePrecision) (dst : MReg) (src : VecMem)
  | toSaturated (src : SsePrecision) (sign : Sign) (dst : Size32Up)
  | truncate
  | unary (op : PackedUnaryOp) (lane : Size) (operands : OrMmx (Unary VecSource))
  | unaryPacked (op : FloatUnaryOp) (precision : Precision) (operands : Unary FloatSource)
  | unaryScalar (op : FloatUnaryOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | unpck (half : Half) (lane : Lane) (operands : OrMmx (Packed VecSource))
  | valign (lane : Size32Up) (operands : Packed VecSource) (count : Bits 8)
  | vblendm (lane : Lane) (operands : Packed VecSource)
  | vbmac (sum : BitSum) (operands : Unmasked)
  | vbroadcast (lane : Lane) (operands : Unary VecMem)
  | vbroadcast32x2 (domain : Domain) (length : Length) (masking : Masking) (dst : VReg)
  | vbroadcastBlock (lane : Lane32Up) (block : VexLength) (form : VecForm Masking) (dst : VReg)
  | vcompress (lane : Lane) (operands : VecDest)
  | vcomx (kind : CompareKind) (precision : IeeePrecision) (left : VReg) (right : FloatScalar)
  | vcvt2ps2phx (operands : Packed FloatSource)
  | vcvthf82ph (operands : Unary VecMem)
  | vcvtne2ps2bf16 (operands : Packed VecSource)
  | vcvtneps2bf16 (operands : Unary VecSource)
  | vcvtph2ps (operands : Unary FloatScalar)
  | vcvtps2ph (operands : VecDest) (mode : Option RoundMode)
  | vcvtps2phSae (masking : Masking) (dst src : VReg) (mode : Option RoundMode)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem) (selector : VReg)
  | vex (length : VexLength) (dst src : VReg)
  | vexpand (lane : Lane) (length : Length) (masking : Masking) (dst : VReg) (src : VecMem)
  | vextract (lane : Lane32Up) (block : VexLength) (operands : VecDest) (index : Bits 8)
  | vgather (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : VReg)
  | vgatherVex (lane : Lane32Up) (index : Size32Up) (length : VexLength) (dst : VReg)
  | vinsert (lane : Lane32Up) (block : VexLength) (operands : Packed VecMem) (index : Bits 8)
  | vmaskmovLoad (lane : Lane32Up) (length : VexLength) (dst mask : VReg) (src : Address)
  | vmaskmovStore (lane : Lane32Up) (length : VexLength) (dst : Address) (mask src : VReg)
  | vmovrs (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : Address)
  | vp2intersect (lane : Size32Up) (length : Length) (pair : Bits 2) (left : VReg)
  | vpbroadcastGpr (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : GprMem)
  | vpbroadcastmb2q (length : Length) (dst : VReg) (src : KReg)
  | vpbroadcastmw2d (length : Length) (dst : VReg) (src : KReg)
  | vpcmp (predicate : IntPredicate) (lane : Size) (operands : MaskOperands VecSource)
  | vpconflict (lane : Size32Up) (operands : Unary VecSource)
  | vpdp (element : Size16Down) (leftSign rightSign : Sign) (overflow : Overflow)
  | vperm (op : VpermOp) (lane : Lane) (operands : Packed VecSource)
  | vperm2 (domain : Domain) (dst left : VReg) (right : VecMem) (control : Bits 8)
  | vpermil (lane : Size32Up) (operands : Packed VecSource)
  | vpmadd52 (half : Half) (operands : Packed VecSource)
  | vpmultishiftqb (operands : Packed VecSource)
  | vpshufbitqmb (operands : MaskOperands VecMem)
  | vpternlog (lane : Size32Up) (operands : Packed VecSource) (table : Bits 8)
  | vscatter (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : Vsib)
  | vshuf (lane : Lane32Up) (operands : Packed VecSource) (control : Bits 8)
  | vtest (lane : Size32Up) (length : VexLength) (left : VReg) (right : VecMem)
  | widen (sign : Sign) (widths : Widths) (operands : Unary VecMem)
(MOVAPS). Both give the same result. -/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## AMX tiles -/
/-! ## Comparison of integer lanes and strings -/
/-! ## Conversion between number formats -/
/-! ## Cryptography -/
/-! ## Floating-point arithmetic and comparison -/
/-! ## Integer arithmetic and logic on lanes -/
/-! ## Mask registers -/
/-! ## MMX moves -/
/-! ## Rearranging lanes -/
/-! ## Rounding, scaling, decomposition, selection, classification and estimates of floats -/
/-! ## Vector moves, widening and narrowing, gathers and scatters -/
/-! ## What lanes hold -/
/-! Instructions on vector, mask and tile registers. -/
/-- `fmaddsub` subtracts in even lanes and adds in odd ones; `fmsubadd` does the reverse. -/
/-- `size` is the low part of a mask register that is used; a write clears the rest. -/
/-- `vfcmulc` and `vfcmaddc` conjugate the right source. -/
/-- A group of twenty rounds. -/
/-- A narrow and a wide lane: byte, word, doubleword or quadword. -/
/-- A product and a third term, either of which may be negated. -/
/-- A quiet comparison raises invalid only on a signaling NaN; a signaling one, on any NaN. -/
/-- An index goes to ECX and a mask to XMM0. -/
/-- Arithmetic on `bfloat16` rounds to nearest and flushes denormals; MXCSR is not used. -/
/-- How each position of the right string is tested against the left string. -/
/-- In mnemonics PH, PS and PD are floats; W, DQ and QQ are integers, unsigned after a U. -/
/-- Integers or floats, as in `Lane`, where the width is fixed. -/
/-- Less and greater compare signed lanes, below and above unsigned ones. Lanes overlap if a bit
/-- Negate no result, every result, or those inside the right string. -/
/-- PSHUFW is `pshuflw` on MMX. -/
/-- Rounding to a multiple of `2 ^ -places`. MXCSR gives the mode if `mode` does not. -/
/-- Row `i` is at `base + disp + i * stride`. -/
/-- The 16-bit elements of memory that are read into 32-bit lanes. -/
/-- The 8-bit floats E5M2 and E4M3. -/
/-- The answer of a comparison for each way two floats can be related. -/
/-- The digits number the operands that are the two factors and the third term. -/
/-- The first and last steps of extending the message schedule of a hash by four words. -/
/-- The operands of a shift by a constant. Only the EVEX form reads memory. -/
/-- The result when just one operand is a NaN. -/
/-- The sign bits of `selector` choose between the sources. In SSE it is XMM0. -/
/-- The suffix of the TILELOADD mnemonic. -/
/-- The width of a lane and, from 32 bits, whether the mnemonic names integers (VMOVDQA32) or floats
/-- What becomes of each 32-bit element of a row. -/
/-- What becomes of the fractional part of a float: the CVT and CVTT mnemonics. -/
/-- What infinity and numbers too large for the format become. -/
/-- Where a significand is put: [1, 2), [1/2, 2), [1/2, 1) or [3/4, 3/2). -/
@[expose] public section
end X86.Insn
inductive AesRound | aesenc | aesenclast | aesdec | aesdeclast
inductive AffineInput | plain | fieldInverse
inductive Aggregation
inductive AlternatingOp | fmaddsub | fmsubadd
inductive Amx
inductive BitSum | or | xor
inductive CompareKind | quiet | signaling
inductive ComplexOp | vfmulc | vfcmulc | vfmaddc | vfcmaddc
inductive Conversion
inductive Crypto
inductive Domain | int | float
inductive Elements | even | odd | broadcast
inductive EstimateOp | rcp | rsqrt
inductive FloatBinaryOp
inductive FloatOp | add | sub | mul | div | min | max
inductive FloatUnaryOp
inductive FmaOp | fmadd | fmsub | fnmadd | fnmsub
inductive FmaOrder | o132 | o213 | o231
inductive Format16 | half | bfloat16
inductive Format8 | bf8 | hf8
inductive Fraction | rounded | truncated
inductive HorizontalOp | hadd | hsub
inductive IeeePrecision | half | single | double
inductive Inexact | reported | suppressed
inductive Interval | oneToTwo | halfToTwo | halfToOne | aroundOne
inductive IntPredicate
inductive Lane | b8 | b16 | b32 | b64 | single | double
inductive Lane32Up | b32 | b64 | single | double
inductive LogicOp | and | andn | or | xor
inductive MaskMove
inductive MaskOp | kadd | kand | kandn | kor | kxnor | kxor
inductive MmxMove
inductive NanRule | nan | number
inductive Narrowing
inductive Negatives | allowed | invalid
inductive Opmask
inductive Overflow | wrap | saturate
inductive PackedOp
inductive PackedUnaryOp | pabs | vplzcnt | vpopcnt | vbitrev
inductive PackSize | wb | dw
inductive PairwiseOp | phaddw | phaddd | phaddsw | phsubw | phsubd | phsubsw
inductive PmaddOp | pmaddwd | pmaddubsw
inductive Polarity | positive | negative | maskedNegative
inductive Precision | half | single | double | bfloat16
inductive RangeOp | min | max | minAbs | maxAbs
inductive RangeSign | left | selected | positive | negative
inductive RowConversion
inductive ScheduleStep | msg1 | msg2
inductive Sha1Stage | first | second | third | fourth
inductive ShaOp
inductive Shifted
inductive ShuffleOp | pshuflw | pshufhw | pshufd | vpermilps | vpermilpd | vpermq | vpermpd
inductive SignBlend
inductive SignKept | kept | cleared
inductive SimdCompare
inductive SimdConvert
inductive SimdFloat
inductive SimdInt
inductive SimdMath
inductive SimdMove
inductive SimdShuffle
inductive SlidingSumOp | mpsadbw | vdbpsadbw
inductive Sm3Op
inductive Sm4Op | key4 | rnds4
inductive SsePrecision | single | double
inductive StrLength
inductive StrOutput | firstIndex | lastIndex | bitMask | charMask
inductive TileHint | none | t1 | rs | rst1
inductive TileProduct
inductive TooLarge | notFinite | largest
inductive VpermOp | vperm | vpermi2 | vpermt2
inductive Widths | bw | bd | bq | wd | wq | dq
is set in both. -/
module
namespace X86.Insn
public import X86.Syntax.General
structure FloatPredicate where
structure RoundGrid where
structure StrCompare where
structure TileAddress where
