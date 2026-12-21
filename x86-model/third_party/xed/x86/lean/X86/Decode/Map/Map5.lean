











       (.packed (.toByte .rounded .bfloat16 .signed) (← unary (floatSource noEr))),
       (.packed (.toByte .rounded .bfloat16 .unsigned) (← unary (floatSource noEr))),
       (.packed (.toByte .truncated .bfloat16 .signed) (← unary (floatSource bf16Sae))),
       (.packed (.toByte .truncated .bfloat16 .unsigned) (← unary (floatSource bf16Sae))),
       (.packed (.toByte .truncated .single .unsigned) (← unary (floatSource sae))),
       (.packed (.toInt .rounded .half .unsigned .b16) (← unary (floatSource er))),
       (.packed (.toInt .rounded .half .unsigned .b32) (← unary (floatSource er))),
       (.packed (.toInt .rounded .half .unsigned .b64) (← unary (floatSource er))),
       (.packed (.toInt .truncated .half .signed .b16) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .half .signed .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .half .signed .b64) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .half .unsigned .b16) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .half .unsigned .b32) (← unary (floatSource sae))),
       (.packed (.toInt .truncated .half .unsigned .b64) (← unary (floatSource sae))),
       (.packed (.toSaturated .double .unsigned .b32) (← unary (floatSource sae))),
       (.packed (.toSaturated .double .unsigned .b64) (← unary (floatSource sae))),
       (.packed (.toSaturated .single .unsigned .b32) (← unary (floatSource sae))),
       (.packed (.toSaturated .single .unsigned .b64) (← unary (floatSource sae))),
       (.toGpr .rounded .half .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .rounded .half .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
       (.toGpr .truncated .half .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
       (.toGpr .truncated .half .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
       (.toGprSaturated .double .signed (← opSize32or64) (← regGpr) (← floatScalar sae)),
       (.toGprSaturated .double .unsigned (← opSize32or64) (← regGpr) (← floatScalar sae)),
       (.toGprSaturated .single .signed (← opSize32or64) (← regGpr) (← floatScalar sae)),
       (.toGprSaturated .single .unsigned (← opSize32or64) (← regGpr) (← floatScalar sae)),
       [evexScalar [.avx512fp16] .size32 (.bytes 4), evexScalar [.avx512fp16] .size64 (.bytes 8)] do
       [evexScalar [.avx512fp16] .size32 (.bytes 4), evexScalar [.avx512fp16] .size64 (.bytes 8)] do
       [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do
       [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do
     checkComxLength
     checkComxLength
     return .amx (.multiplyAdd (.fp8 .bf8 .bf8) (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd (.fp8 .bf8 .hf8) (← tileReg) (← tileRm) (← vvvvTile))]
     return .amx (.multiplyAdd (.fp8 .hf8 .bf8) (← tileReg) (← tileRm) (← vvvvTile)),
     return .amx (.multiplyAdd (.fp8 .hf8 .hf8) (← tileReg) (← tileRm) (← vvvvTile)),
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert
     return .simdConvert (.biasedToFp8 .bf8 .largest (← packed vecSource)),
     return .simdConvert (.biasedToFp8 .hf8 .largest (← packed vecSource)),
     return .simdConvert (.biasedToFp8 .hf8 .notFinite (← packed vecSource)),
     return .simdConvert (.halfPairToFp8 .bf8 .largest (← packed vecSource)),
     return .simdConvert (.halfPairToFp8 .hf8 .largest (← packed vecSource)),
     return .simdConvert (.halfPairToFp8 .hf8 .notFinite (← packed vecSource)),
     return .simdConvert (.halfToFp8 .bf8 .largest (← unary vecSource)),
     return .simdConvert (.halfToFp8 .hf8 .largest (← unary vecSource)),
     return .simdConvert (.halfToFp8 .hf8 .notFinite (← unary vecSource)),
     return .simdConvert (.packed (.float .double .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.float .half .double) (← unary (floatSource sae))),
     return .simdConvert (.packed (.float .single .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .signed .b16 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .signed .b32 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .signed .b64 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b16 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b32 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.fromInt .unsigned .b64 .half) (← unary (floatSource er))),
     return .simdConvert (.packed (.toByte .rounded .half .signed) (← unary (floatSource er))),
     return .simdConvert (.packed (.toByte .rounded .half .unsigned) (← unary (floatSource er))),
     return .simdConvert (.packed (.toByte .rounded .single .signed) (← unary (floatSource er))),
     return .simdConvert (.packed (.toByte .rounded .single .unsigned) (← unary (floatSource er))),
     return .simdConvert (.packed (.toByte .truncated .half .signed) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toByte .truncated .half .unsigned) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toByte .truncated .single .signed) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toInt .rounded .half .signed .b16) (← unary (floatSource er))),
     return .simdConvert (.packed (.toInt .rounded .half .signed .b32) (← unary (floatSource er))),
     return .simdConvert (.packed (.toInt .rounded .half .signed .b64) (← unary (floatSource er))),
     return .simdConvert (.packed (.toSaturated .double .signed .b32) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toSaturated .double .signed .b64) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toSaturated .single .signed .b32) (← unary (floatSource sae))),
     return .simdConvert (.packed (.toSaturated .single .signed .b64) (← unary (floatSource sae))),
     return .simdConvert (.scalar .double .half (← scalar (floatScalar er))),
     return .simdConvert (.scalar .half .double (← scalar (floatScalar sae))),
     return .simdConvert (.scalar .single .half (← scalar (floatScalar er))),
     return .simdConvert (.vcvthf82ph (← unary vecMem))]
     return .simdConvert (← convertFromGpr .signed .half),
     return .simdConvert (← convertFromGpr .unsigned .half),
     return .simdFloat (.comis .quiet .half (← vecReg) (← scalarSource sae)),
     return .simdFloat (.comis .signaling .bfloat16 (← vecReg) (← scalarSource noEr)),
     return .simdFloat (.comis .signaling .half (← vecReg) (← scalarSource sae)),
     return .simdFloat (.packed .add .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.packed .add .half (← packed (floatSource er))),
     return .simdFloat (.packed .div .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.packed .div .half (← packed (floatSource er))),
     return .simdFloat (.packed .max .bfloat16 (← packed (floatSource sae))),
     return .simdFloat (.packed .max .half (← packed (floatSource sae))),
     return .simdFloat (.packed .min .bfloat16 (← packed (floatSource sae))),
     return .simdFloat (.packed .min .half (← packed (floatSource sae))),
     return .simdFloat (.packed .mul .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.packed .mul .half (← packed (floatSource er))),
     return .simdFloat (.packed .sub .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.packed .sub .half (← packed (floatSource er))),
     return .simdFloat (.scalar .add .half (← scalar (floatScalar er))),
     return .simdFloat (.scalar .div .half (← scalar (floatScalar er))),
     return .simdFloat (.scalar .max .half (← scalar (floatScalar sae)))]
     return .simdFloat (.scalar .min .half (← scalar (floatScalar sae))),
     return .simdFloat (.scalar .mul .half (← scalar (floatScalar er))),
     return .simdFloat (.scalar .sub .half (← scalar (floatScalar er))),
     return .simdFloat (.sqrtPacked .bfloat16 (← unary (floatSource er))),
     return .simdFloat (.sqrtPacked .half (← unary (floatSource er))),
     return .simdFloat (.sqrtScalar .half (← scalar (floatScalar er))),
     return .simdFloat (.vcomx .quiet .half (← vecReg) (← floatScalar sae)),
     return .simdFloat (.vcomx .signaling .half (← vecReg) (← floatScalar sae))]
     return .simdMove (.movFromInt (← encoding) .b16 (← vecReg) (← gprMem)),
     return .simdMove (.movFromInt (← encoding) .b16 (← vecReg) (← gprMem)),
     return .simdMove (.movLowest (← encoding) .b16 (← vecReg) (← vecRm)),
     return .simdMove (.movLowest (← encoding) .b16 (← vecRm) (← vecReg)),
     return .simdMove (.movScalar .b16 (← merged masking vecReg vecRm)),
     return .simdMove (.movScalar .b16 (← merged masking vecRm vecReg)),
     return .simdMove (.movScalarLoad .b16 (← scalarForm masking) (← vecReg) (← mem)),
     return .simdMove (.movScalarStore .b16 (← scalarForm mergeMask) (← mem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b16 (← gprMem) (← vecReg)),
     return .simdMove (.movToInt (← encoding) .b16 (← gprMem) (← vecReg))]
     return .simdMove (.vmovrs .b16 (← length) (← masking) (← vecReg) (← mem))]
     return .simdMove (.vmovrs .b32 (← length) (← masking) (← vecReg) (← mem)),
     return .simdMove (.vmovrs .b64 (← length) (← masking) (← vecReg) (← mem)),
     return .simdMove (.vmovrs .b8 (← length) (← masking) (← vecReg) (← mem)),
   bfloat16Op .p66 0x0551 do  -- VSQRTBF16
   bfloat16Op .p66 0x0558 do  -- VADDBF16
   bfloat16Op .p66 0x0559 do  -- VMULBF16
   bfloat16Op .p66 0x055C do  -- VSUBBF16
   bfloat16Op .p66 0x055D do  -- VMINBF16
   bfloat16Op .p66 0x055E do  -- VDIVBF16
   bfloat16Op .p66 0x055F do  -- VMAXBF16
   given [.avx10v2] <| vector .np 0x0569 [evex [.avx10] .w0 (.full 2)] do  -- VCVTPH2IBS
   given [.avx10v2] <| vector .np 0x056A [evex [.avx10] .w0 (.full 2)] do  -- VCVTTPH2IUBS
   given [.avx10v2] <| vector .np 0x056B [evex [.avx10] .w0 (.full 2)] do  -- VCVTPH2IUBS
   given [.avx10v2] <| vector .np 0x056C [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2UDQS
   given [.avx10v2] <| vector .np 0x056C [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2UDQS
   given [.avx10v2] <| vector .np 0x056D [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2DQS
   given [.avx10v2] <| vector .np 0x056D [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2DQS
   given [.avx10v2] <| vector .p66 0x0568 [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2IBS
   given [.avx10v2] <| vector .p66 0x0569 [evex [.avx10] .w0 (.full 4)] do  -- VCVTPS2IBS
   given [.avx10v2] <| vector .p66 0x056A [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2IUBS
   given [.avx10v2] <| vector .p66 0x056B [evex [.avx10] .w0 (.full 4)] do  -- VCVTPS2IUBS
   given [.avx10v2] <| vector .p66 0x056C [evex [.avx10] .w0 (.half 4)] do  -- VCVTTPS2UQQS
   given [.avx10v2] <| vector .p66 0x056C [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2UQQS
   given [.avx10v2] <| vector .p66 0x056D [evex [.avx10] .w0 (.half 4)] do  -- VCVTTPS2QQS
   given [.avx10v2] <| vector .p66 0x056D [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2QQS
   given [.avx10v2] <| vector .pF2 0x0568 [evex [.avx10] .w0 (.full 2)] do  -- VCVTTBF162IBS
   given [.avx10v2] <| vector .pF2 0x0569 [evex [.avx10] .w0 (.full 2)] do  -- VCVTBF162IBS
   given [.avx10v2] <| vector .pF2 0x056A [evex [.avx10] .w0 (.full 2)] do  -- VCVTTBF162IUBS
   given [.avx10v2] <| vector .pF2 0x056B [evex [.avx10] .w0 (.full 2)] do  -- VCVTBF162IUBS
   given [.memory] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
   given [.memory] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
   given [.memory] <| vector .pF3 0x056E [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do  -- VMOVW
   given [.memory] <| vector .pF3 0x057E [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do  -- VMOVW
   given [.only64] <| vector .p66 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPHF8PS
   given [.only64] <| vector .pF2 0x056F [evex [.avx10, .movrs] .w0 .fullMem] do  -- VMOVRSB
   given [.only64] <| vector .pF2 0x056F [evex [.avx10, .movrs] .w1 .fullMem] do  -- VMOVRSW
   given [.only64] <| vector .pF2 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPBHF8PS
   given [.only64] <| vector .pF3 0x056F [evex [.avx10, .movrs] .w0 .fullMem] do  -- VMOVRSD
   given [.only64] <| vector .pF3 0x056F [evex [.avx10, .movrs] .w1 .fullMem] do  -- VMOVRSQ
   given [.only64] <| vector .pF3 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPHBF8PS
   given [.register] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
   given [.register] <| vector .pF3 0x056E  -- VMOVW
   given [.register] <| vector .pF3 0x057E  -- VMOVW
   vector .np 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8
   vector .np 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8S
   vector .np 0x051D [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VCVTSS2SH
   vector .np 0x052E [evexScalar16] do  -- VUCOMISH
   vector .np 0x052F [evexScalar16] do  -- VCOMISH
   vector .np 0x0558 [evex16] do  -- VADDPH
   vector .np 0x0559 [evex16] do  -- VMULPH
   vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2PD
   vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTDQ2PH
   vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTQQ2PH
   vector .np 0x055C [evex16] do  -- VSUBPH
   vector .np 0x055D [evex16] do  -- VMINPH
   vector .np 0x055E [evex16] do  -- VDIVPH
   vector .np 0x055F [evex16] do  -- VMAXPH
   vector .np 0x0578 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTTPH2UDQ
   vector .np 0x0579 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2UDQ
   vector .np 0x057C [evex16] do  -- VCVTTPH2UW
   vector .np 0x057D [evex16] do  -- VCVTPH2UW
   vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTPS2PHX
   vector .p66 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMISBF16
   vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTPD2PH
   vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2DQ
   vector .p66 0x056E [evex128 [.avx512fp16] .wig (.bytes 2)] do  -- VMOVW
   vector .p66 0x0578 [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTTPH2UQQ
   vector .p66 0x0579 [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2UQQ
   vector .p66 0x057A [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTTPH2QQ
   vector .p66 0x057B [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2QQ
   vector .p66 0x057C [evex16] do  -- VCVTTPH2W
   vector .p66 0x057D [evex16] do  -- VCVTPH2W
   vector .p66 0x057E [evex128 [.avx512fp16] .wig (.bytes 2)] do  -- VMOVW
   vector .pF2 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8
   vector .pF2 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8S
   vector .pF2 0x051E [evexWhen .avx10Aux .w0 .halfMem] do  -- VCVTHF82PH
   vector .pF2 0x055A [evexScalar [.avx512fp16] .w1 (.bytes 8)] do  -- VCVTSD2SH
   vector .pF2 0x056C [evexWhen .avx10v2 .wig (.bytes 8)] do  -- VCVTTSD2USIS
   vector .pF2 0x056D [evexWhen .avx10v2 .wig (.bytes 8)] do  -- VCVTTSD2SIS
   vector .pF2 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2BF8S
   vector .pF2 0x057A [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTUDQ2PH
   vector .pF2 0x057A [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTUQQ2PH
   vector .pF2 0x057D [evex16] do  -- VCVTUW2PH
   vector .pF3 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8
   vector .pF3 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8S
   vector .pF3 0x052C [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTTSH2SI
   vector .pF3 0x052D [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTSH2SI
   vector .pF3 0x052E [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VUCOMXSH
   vector .pF3 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMXSH
   vector .pF3 0x0551 [evexScalar16] do  -- VSQRTSH
   vector .pF3 0x0558 [evexScalar16] do  -- VADDSH
   vector .pF3 0x0559 [evexScalar16] do  -- VMULSH
   vector .pF3 0x055A [evexScalar16] do  -- VCVTSH2SD
   vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTTPH2DQ
   vector .pF3 0x055C [evexScalar16] do  -- VSUBSH
   vector .pF3 0x055D [evexScalar16] do  -- VMINSH
   vector .pF3 0x055E [evexScalar16] do  -- VDIVSH
   vector .pF3 0x055F [evexScalar16] do  -- VMAXSH
   vector .pF3 0x056C [evexWhen .avx10v2 .wig (.bytes 4)] do  -- VCVTTSS2USIS
   vector .pF3 0x056D [evexWhen .avx10v2 .wig (.bytes 4)] do  -- VCVTTSS2SIS
   vector .pF3 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2BF8S
   vector .pF3 0x0578 [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTTSH2USI
   vector .pF3 0x0579 [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTSH2USI
   vector .pF3 0x057B  -- VCVTUSI2SH
   vector .pF3 0x057D [evex16] do  -- VCVTW2PH
  [given [.avx10v2] <| vector .np 0x0568 [evex [.avx10] .w0 (.full 2)] do  -- VCVTTPH2IBS
  [given [.only64] <| vector .np 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPBF8PS
  [given [.register] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
  [vector .np 0x0551 [evex16] do  -- VSQRTPH
  [vector .np 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2BF8S
  [vector .pF3 0x052A  -- VCVTSI2SH
  row051x ++ row052x ++ row055x ++ row056x ++ row057x ++ row05Fx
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
/-! VEX and EVEX map 5.
@[expose] public section
def map5Lines : List Line :=
def row051x : List Line :=
def row052x : List Line :=
def row055x : List Line :=
def row056x : List Line :=
def row057x : List Line :=
def row05Fx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Line
public import X86.Decode.SimdField
