


























      [unary vecSource x]
      fraction p sign
      imm8 (modeByte mode)]
      vectorGpr src] sign p
    fromGpr [opSize32or64 sz, fromGprRounding sz p (.static mode), vecReg dst, vvvvVec left,
    List Operands → List Form :=
    List Operands → List Form :=
    loadSingles [vexLength l, vecReg dst, mem src] format elements
    toByte [unary (floatSource (byteRounding fraction src)) x] fraction src sign
    toGpr [opSize32or64 sz, regGpr dst, scalarSource (fractionRounding fraction) src]
    toGprSaturated [opSize32or64 sz, regGpr dst, floatScalar sae src] p sign
    toHalves [sae .sae, encoding .evex, length .v512, masking k, vecRm dst, vecReg src,
    vector .np 0x0F2C [sse [.sse]] [mmxReg dst, vecMem src]
    vector .np 0x0F2D [sse [.sse]] [mmxReg dst, vecMem src]
    vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
    vector .p66 0x0578 [evex [.avx512fp16] .w0 (.quarter 2)] x
    vector .p66 0x0579 [evex [.avx512fp16] .w0 (.quarter 2)] x
    vector .p66 0x057A [evex [.avx512fp16] .w0 (.quarter 2)] x
    vector .p66 0x0F2A [sse [.sse2]] [vecReg dst, mmxMem src]
    vector .p66 0x0F2C [sse [.sse2]] [mmxReg dst, vecMem src]
    vector .p66 0x0F2D [sse [.sse2]] [mmxReg dst, vecMem src]
    vector .p66 0x0F3813 [vex [.f16c] .w0, evex [] .w0 .halfMem] [unary (floatScalar sae) x]
    vector .p66 0x0F3867 [evexWhen .avx10Aux .w0 (.full 4)] [packed (floatSource er) x]
    vector .p66 0x0F78 [evex [.avx512dq] .w0 (.half 4)] x
    vector .p66 0x0F78 [evex [.avx512dq] .w1 (.full 8)] x
    vector .pF2 0x0F2A [sse [.sse2], vexAvx, evexInt32 [], evexInt64 []] x
    vector .pF2 0x0F2C [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] x
    vector .pF2 0x0F2D [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] x
    vector .pF2 0x0F3872 [evex [.avx512bf16] .w0 (.full 4)] [packed vecSource x]
    vector .pF2 0x0F78 [evexScalar [] .wig (.bytes 8)] x
    vector .pF2 0x0F79 [evexScalar [] .wig (.bytes 8)] x
    vector .pF3 0x052A [evexInt32 [.avx512fp16], evexInt64 [.avx512fp16]] x
    vector .pF3 0x052C [evexScalar [.avx512fp16] .wig (.bytes 2)] x
    vector .pF3 0x052D [evexScalar [.avx512fp16] .wig (.bytes 2)] x
    vector .pF3 0x0578 [evexScalar [.avx512fp16] .wig (.bytes 2)] x
    vector .pF3 0x0579 [evexScalar [.avx512fp16] .wig (.bytes 2)] x
    vector .pF3 0x057B [evexInt32 [.avx512fp16], evexInt64 [.avx512fp16]] x
    vector .pF3 0x0F2A [sse [.sse], vexAvx, evexInt32 [], evexInt64 []] x
    vector .pF3 0x0F2C [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] x
    vector .pF3 0x0F2D [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] x
    vector .pF3 0x0F3872 [vex [.avxNeConvert] .w0, evex [.avx512bf16] .w0 (.full 4)]
    vector .pF3 0x0F78 [evexScalar [] .wig (.bytes 4)] x
    vector .pF3 0x0F79 [evexScalar [] .wig (.bytes 4)] x
    vector .pF3 0x0FE6 [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
  vector .p66 0x0F3A1D [vex [.f16c] .w0, evex [] .w0 .halfMem] x
  vector p (fp8Code format tooLarge) [evexWhen .avx10Aux .w0 (.full 2)]
  vectorIf [.avx10v2] p code [evex [.avx10] w t]
  | .b32, .double => ignoredEr
  | .bf8, .largest => 0x0574  -- VCVTPH2BF8S VCVT2PH2BF8S VCVTBIASPH2BF8S
  | .bf8, .notFinite => 0x0F3874  -- VCVTPH2BF8 VCVT2PH2BF8 VCVTBIASPH2BF8
  | .bfloat16, .broadcast => vector .pF3 0x0F38B1 [vex [.avxNeConvert] .w0] x  -- VBCSTNEBF162PS
  | .bfloat16, .even => vector .pF3 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEEBF162PS
  | .bfloat16, .odd => vector .pF2 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEOBF162PS
  | .biasedToFp8 format tooLarge x => toFp8 .np format tooLarge [packed vecSource x]
  | .double, .half => vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTPD2PH
  | .double, .half => vector .pF2 0x055A [evexScalar [.avx512fp16] .w1 (.bytes 8)] x  -- VCVTSD2SH
  | .double, .signed => vector .pF2 0x056D [evexWhen .avx10v2 .wig (.bytes 8)] x  -- VCVTTSD2SIS
  | .double, .signed, .b32 => avx10v2Op .np 0x056D .w1 (.full 8) x  -- VCVTTPD2DQS
  | .double, .signed, .b32 => vector .p66 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTTPD2DQ
  | .double, .signed, .b32 => vector .pF2 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTPD2DQ
  | .double, .signed, .b64 => avx10v2Op .p66 0x056D .w1 (.full 8) x  -- VCVTTPD2QQS
  | .double, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTTPD2QQ
  | .double, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2QQ
  | .double, .single => vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] x  -- CVTPD2PS
  | .double, .single => vector .pF2 0x0F5A [sse [.sse2], vexAvx, evexScalar64] x  -- CVTSD2SS
  | .double, .unsigned => vector .pF2 0x056C [evexWhen .avx10v2 .wig (.bytes 8)] x  -- VCVTTSD2USIS
  | .double, .unsigned, .b32 => avx10v2Op .np 0x056C .w1 (.full 8) x  -- VCVTTPD2UDQS
  | .double, .unsigned, .b32 => vector .np 0x0F78 [evex64] x  -- VCVTTPD2UDQ
  | .double, .unsigned, .b32 => vector .np 0x0F79 [evex64] x  -- VCVTPD2UDQ
  | .double, .unsigned, .b64 =>  -- VCVTTPD2UQQ
  | .double, .unsigned, .b64 => avx10v2Op .p66 0x056C .w1 (.full 8) x  -- VCVTTPD2UQQS
  | .double, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2UQQ
  | .float src dst => floatToFloat [unary (floatSource (floatRoundingTo src dst)) x] src dst
  | .fromGpr sign sz p x => fromGpr [opSize32or64 sz, mergeInto gprMem x] sign p
  | .fromGprStatic sign sz p mode dst left src =>
  | .fromInt sign src dst => intToFloat [unary (floatSource (intRounding src dst)) x] sign src dst
  | .fromMmx .double dst src =>  -- CVTPI2PD
  | .fromMmx .single dst src => vector .np 0x0F2A [sse [.sse]] [vecReg dst, mmxMem src]  -- CVTPI2PS
  | .half, .broadcast => vector .p66 0x0F38B1 [vex [.avxNeConvert] .w0] x  -- VBCSTNESH2PS
  | .half, .double => vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2PD
  | .half, .double => vector .pF3 0x055A [evexScalar16] x  -- VCVTSH2SD
  | .half, .even => vector .p66 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEEPH2PS
  | .half, .odd => vector .np 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEOPH2PS
  | .half, .signed, .b16 => vector .p66 0x057C [evex16] x  -- VCVTTPH2W
  | .half, .signed, .b16 => vector .p66 0x057D [evex16] x  -- VCVTPH2W
  | .half, .signed, .b32 => vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2DQ
  | .half, .signed, .b32 => vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2DQ
  | .half, .signed, .b64 =>  -- VCVTTPH2QQ
  | .half, .signed, .b64 => vector .p66 0x057B [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2QQ
  | .half, .single => vector .np 0x0613 [evexScalar16] x  -- VCVTSH2SS
  | .half, .single => vector .p66 0x0613 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2PSX
  | .half, .unsigned, .b16 => vector .np 0x057C [evex16] x  -- VCVTTPH2UW
  | .half, .unsigned, .b16 => vector .np 0x057D [evex16] x  -- VCVTPH2UW
  | .half, .unsigned, .b32 => vector .np 0x0578 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2UDQ
  | .half, .unsigned, .b32 => vector .np 0x0579 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2UDQ
  | .half, .unsigned, .b64 =>  -- VCVTPH2UQQ
  | .half, .unsigned, .b64 =>  -- VCVTTPH2UQQ
  | .half, _ | .single, .double => sae
  | .halfPairToFp8 format tooLarge x => toFp8 .pF2 format tooLarge [packed vecSource x]
  | .halfToFp8 format tooLarge x => toFp8 .pF3 format tooLarge [unary vecSource x]
  | .hf8, .largest => 0x051B  -- VCVTPH2HF8S VCVT2PH2HF8S VCVTBIASPH2HF8S
  | .hf8, .notFinite => 0x0518  -- VCVTPH2HF8 VCVT2PH2HF8 VCVTBIASPH2HF8
  | .loadSingles format elements l dst src =>
  | .packed k x => conversion x k
  | .rounded => er
  | .rounded, .bfloat16 => noEr
  | .rounded, .bfloat16, .signed => avx10v2Op .pF2 0x0569 .w0 (.full 2) x  -- VCVTBF162IBS
  | .rounded, .bfloat16, .unsigned => avx10v2Op .pF2 0x056B .w0 (.full 2) x  -- VCVTBF162IUBS
  | .rounded, .double, .signed =>  -- CVTSD2SI
  | .rounded, .double, .unsigned =>  -- VCVTSD2USI
  | .rounded, .half, .signed =>  -- VCVTSH2SI
  | .rounded, .half, .signed => avx10v2Op .np 0x0569 .w0 (.full 2) x  -- VCVTPH2IBS
  | .rounded, .half, .unsigned =>  -- VCVTSH2USI
  | .rounded, .half, .unsigned => avx10v2Op .np 0x056B .w0 (.full 2) x  -- VCVTPH2IUBS
  | .rounded, .single, .signed =>  -- CVTSS2SI
  | .rounded, .single, .signed => avx10v2Op .p66 0x0569 .w0 (.full 4) x  -- VCVTPS2IBS
  | .rounded, .single, .unsigned =>  -- VCVTSS2USI
  | .rounded, .single, .unsigned => avx10v2Op .p66 0x056B .w0 (.full 4) x  -- VCVTPS2IUBS
  | .scalar src dst x => scalarToScalar [scalar (floatScalar (floatRoundingTo src dst)) x] src dst
  | .signed, .b16, .half => vector .pF3 0x057D [evex16] x  -- VCVTW2PH
  | .signed, .b32, .double =>  -- CVTDQ2PD
  | .signed, .b32, .half => vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTDQ2PH
  | .signed, .b32, .single => vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTDQ2PS
  | .signed, .b64, .double => vector .pF3 0x0FE6 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PD
  | .signed, .b64, .half => vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTQQ2PH
  | .signed, .b64, .single => vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PS
  | .signed, .double =>  -- CVTSI2SD
  | .signed, .half =>  -- VCVTSI2SH
  | .signed, .single =>  -- CVTSI2SS
  | .single, .double =>  -- CVTPS2PD
  | .single, .double => vector .pF3 0x0F5A [sse [.sse2], vexAvx, evexScalar32] x  -- CVTSS2SD
  | .single, .half => vector .np 0x051D [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VCVTSS2SH
  | .single, .half => vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTPS2PHX
  | .single, .signed => vector .pF3 0x056D [evexWhen .avx10v2 .wig (.bytes 4)] x  -- VCVTTSS2SIS
  | .single, .signed, .b32 => avx10v2Op .np 0x056D .w0 (.full 4) x  -- VCVTTPS2DQS
  | .single, .signed, .b32 => vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTPS2DQ
  | .single, .signed, .b32 => vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTTPS2DQ
  | .single, .signed, .b64 => avx10v2Op .p66 0x056D .w0 (.half 4) x  -- VCVTTPS2QQS
  | .single, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTTPS2QQ
  | .single, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2QQ
  | .single, .unsigned => vector .pF3 0x056C [evexWhen .avx10v2 .wig (.bytes 4)] x  -- VCVTTSS2USIS
  | .single, .unsigned, .b32 => avx10v2Op .np 0x056C .w0 (.full 4) x  -- VCVTTPS2UDQS
  | .single, .unsigned, .b32 => vector .np 0x0F78 [evex32] x  -- VCVTTPS2UDQ
  | .single, .unsigned, .b32 => vector .np 0x0F79 [evex32] x  -- VCVTPS2UDQ
  | .single, .unsigned, .b64 =>  -- VCVTTPS2UQQ
  | .single, .unsigned, .b64 => avx10v2Op .p66 0x056C .w0 (.half 4) x  -- VCVTTPS2UQQS
  | .single, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2UQQ
  | .toByte fraction src sign =>
  | .toGpr fraction p sign sz dst src =>
  | .toGprSaturated p sign sz dst src =>
  | .toInt .rounded src sign dst => roundedToInt [unary (floatSource er) x] src sign dst
  | .toInt .truncated src sign dst => truncatedToInt [unary (floatSource sae) x] src sign dst
  | .toMmx .rounded .double dst src =>  -- CVTPD2PI
  | .toMmx .rounded .single dst src =>  -- CVTPS2PI
  | .toMmx .truncated .double dst src =>  -- CVTTPD2PI
  | .toMmx .truncated .single dst src =>  -- CVTTPS2PI
  | .toSaturated src sign dst => toSaturated [unary (floatSource sae) x] src sign dst
  | .truncated => sae
  | .truncated, .bfloat16 => bf16Sae
  | .truncated, .bfloat16, .signed => avx10v2Op .pF2 0x0568 .w0 (.full 2) x  -- VCVTTBF162IBS
  | .truncated, .bfloat16, .unsigned => avx10v2Op .pF2 0x056A .w0 (.full 2) x  -- VCVTTBF162IUBS
  | .truncated, .double, .signed =>  -- CVTTSD2SI
  | .truncated, .double, .unsigned =>  -- VCVTTSD2USI
  | .truncated, .half, .signed =>  -- VCVTTSH2SI
  | .truncated, .half, .signed => avx10v2Op .np 0x0568 .w0 (.full 2) x  -- VCVTTPH2IBS
  | .truncated, .half, .unsigned =>  -- VCVTTSH2USI
  | .truncated, .half, .unsigned => avx10v2Op .np 0x056A .w0 (.full 2) x  -- VCVTTPH2IUBS
  | .truncated, .single, .signed =>  -- CVTTSS2SI
  | .truncated, .single, .signed => avx10v2Op .p66 0x0568 .w0 (.full 4) x  -- VCVTTPS2IBS
  | .truncated, .single, .unsigned =>  -- VCVTTSS2USI
  | .truncated, .single, .unsigned => avx10v2Op .p66 0x056A .w0 (.full 4) x  -- VCVTTPS2IUBS
  | .unsigned, .b16, .half => vector .pF2 0x057D [evex16] x  -- VCVTUW2PH
  | .unsigned, .b32, .double => vector .pF3 0x0F7A [evex [] .w0 (.half 4)] x  -- VCVTUDQ2PD
  | .unsigned, .b32, .half => vector .pF2 0x057A [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTUDQ2PH
  | .unsigned, .b32, .single => vector .pF2 0x0F7A [evex32] x  -- VCVTUDQ2PS
  | .unsigned, .b64, .double => vector .pF3 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PD
  | .unsigned, .b64, .half => vector .pF2 0x057A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTUQQ2PH
  | .unsigned, .b64, .single => vector .pF2 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PS
  | .unsigned, .double => vector .pF2 0x0F7B [evexInt32 [], evexInt64 []] x  -- VCVTUSI2SD
  | .unsigned, .half =>  -- VCVTUSI2SH
  | .unsigned, .single => vector .pF3 0x0F7B [evexInt32 [], evexInt64 []] x  -- VCVTUSI2SS
  | .vcvt2ps2phx x =>
  | .vcvthf82ph x => vector .pF2 0x051E [evexWhen .avx10Aux .w0 .halfMem] [unary vecMem x]
  | .vcvtne2ps2bf16 x =>
  | .vcvtneps2bf16 x =>
  | .vcvtph2ps x =>
  | .vcvtps2ph x mode => toHalves [vecDest x, imm8 (modeByte mode)]
  | .vcvtps2phSae k dst src mode =>
  | _, _ => []
  | _, _ => []
  | _, _ => er
  | _, _ => er
  | _, _, _ => []
  | _, _, _ => []
  | _, _, _ => []
  | _, _, _ => []
  | fraction, _ => fractionRounding fraction
--
--
--
--       http://www.apache.org/licenses/LICENSE-2.0
--   distributed under the License is distributed on an "AS IS" BASIS,
--   Licensed under the Apache License, Version 2.0 (the "License");
--   limitations under the License.
--   See the License for the specific language governing permissions and
--   Unless required by applicable law or agreed to in writing, software
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
-- Modified by Anthropic, 2026-12-13
/-! Forms of conversions between number formats.
@[expose] public section
def avx10v2Op (p : MandatoryPrefix) (code : Nat) (w : WBit) (t : TupleType) :
def byteRounding : Fraction → Precision → Rounding → Operands
def conversion (x : Unary FloatSource) : Conversion → List Form
def evexInt32 (needs : List Feature) : Encodings := evexScalar needs .size32 (.bytes 4)
def evexInt64 (needs : List Feature) : Encodings := evexScalar needs .size64 (.bytes 8)
def floatRoundingTo : IeeePrecision → IeeePrecision → Rounding → Operands
def floatToFloat (x : List Operands) : IeeePrecision → IeeePrecision → List Form
def fp8Code : Format8 → TooLarge → Nat
def fractionRounding : Fraction → Rounding → Operands
def fromGpr (x : List Operands) : Sign → IeeePrecision → List Form
def intRounding : Size16Up → IeeePrecision → Rounding → Operands
def intToFloat (x : List Operands) : Sign → Size16Up → IeeePrecision → List Form
def loadSingles (x : List Operands) : Format16 → Elements → List Form
def roundedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
def scalarToScalar (x : List Operands) : IeeePrecision → IeeePrecision → List Form
def simdConvertForms : SimdConvert → List Form
def toByte (x : List Operands) : Fraction → Precision → Sign → List Form
def toFp8 (p : MandatoryPrefix) (format : Format8) (tooLarge : TooLarge) :
def toGpr (x : List Operands) : Fraction → IeeePrecision → Sign → List Form
def toGprSaturated (x : List Operands) : SsePrecision → Sign → List Form
def toHalves (x : List Operands) : List Form :=
def toSaturated (x : List Operands) : SsePrecision → Sign → Size32Up → List Form
def truncatedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SimdField
