-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Decode.Line
public import X86.Decode.SimdField

/-! VEX and EVEX map 5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row051x : List Line :=
  [given [.register] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalar .b16 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalarLoad .b16 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalar .b16 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalarStore .b16 (← scalarForm mergeMask) (← mem) (← vecReg)),
   vector .np 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8
     return .simdConvert (.biasedToFp8 .hf8 .notFinite (← packed vecSource)),
   vector .pF3 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8
     return .simdConvert (.halfToFp8 .hf8 .notFinite (← unary vecSource)),
   vector .pF2 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8
     return .simdConvert (.halfPairToFp8 .hf8 .notFinite (← packed vecSource)),
   vector .np 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8S
     return .simdConvert (.biasedToFp8 .hf8 .largest (← packed vecSource)),
   vector .pF3 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8S
     return .simdConvert (.halfToFp8 .hf8 .largest (← unary vecSource)),
   vector .pF2 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8S
     return .simdConvert (.halfPairToFp8 .hf8 .largest (← packed vecSource)),
   vector .np 0x051D [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VCVTSS2SH
     return .simdConvert (.scalar .single .half (← scalar (floatScalar er))),
   vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTPS2PHX
     return .simdConvert (.packed (.float .single .half) (← unary (floatSource er))),
   vector .pF2 0x051E [evexWhen .avx10Aux .w0 .halfMem] do  -- VCVTHF82PH
     return .simdConvert (.vcvthf82ph (← unary vecMem))]

def row052x : List Line :=
  [vector .pF3 0x052A  -- VCVTSI2SH
       [evexScalar [.avx512fp16] .size32 (.bytes 4), evexScalar [.avx512fp16] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .half),
   vector .pF3 0x052C [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTTSH2SI
     return .simdConvert
       (.toGpr .truncated .half .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .pF3 0x052D [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTSH2SI
     return .simdConvert
       (.toGpr .rounded .half .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .np 0x052E [evexScalar16] do  -- VUCOMISH
     return .simdFloat (.comis .quiet .half (← vecReg) (← scalarSource sae)),
   vector .pF3 0x052E [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VUCOMXSH
     checkComxLength
     return .simdFloat (.vcomx .quiet .half (← vecReg) (← floatScalar sae)),
   vector .np 0x052F [evexScalar16] do  -- VCOMISH
     return .simdFloat (.comis .signaling .half (← vecReg) (← scalarSource sae)),
   vector .p66 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMISBF16
     return .simdFloat (.comis .signaling .bfloat16 (← vecReg) (← scalarSource noEr)),
   vector .pF3 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMXSH
     checkComxLength
     return .simdFloat (.vcomx .signaling .half (← vecReg) (← floatScalar sae))]

def row055x : List Line :=
  [vector .np 0x0551 [evex16] do  -- VSQRTPH
     return .simdFloat (.sqrtPacked .half (← unary (floatSource er))),
   bfloat16Op .p66 0x0551 do  -- VSQRTBF16
     return .simdFloat (.sqrtPacked .bfloat16 (← unary (floatSource er))),
   vector .pF3 0x0551 [evexScalar16] do  -- VSQRTSH
     return .simdFloat (.sqrtScalar .half (← scalar (floatScalar er))),
   vector .np 0x0558 [evex16] do  -- VADDPH
     return .simdFloat (.packed .add .half (← packed (floatSource er))),
   bfloat16Op .p66 0x0558 do  -- VADDBF16
     return .simdFloat (.packed .add .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x0558 [evexScalar16] do  -- VADDSH
     return .simdFloat (.scalar .add .half (← scalar (floatScalar er))),
   vector .np 0x0559 [evex16] do  -- VMULPH
     return .simdFloat (.packed .mul .half (← packed (floatSource er))),
   bfloat16Op .p66 0x0559 do  -- VMULBF16
     return .simdFloat (.packed .mul .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x0559 [evexScalar16] do  -- VMULSH
     return .simdFloat (.scalar .mul .half (← scalar (floatScalar er))),
   vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2PD
     return .simdConvert (.packed (.float .half .double) (← unary (floatSource sae))),
   vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTPD2PH
     return .simdConvert (.packed (.float .double .half) (← unary (floatSource er))),
   vector .pF3 0x055A [evexScalar16] do  -- VCVTSH2SD
     return .simdConvert (.scalar .half .double (← scalar (floatScalar sae))),
   vector .pF2 0x055A [evexScalar [.avx512fp16] .w1 (.bytes 8)] do  -- VCVTSD2SH
     return .simdConvert (.scalar .double .half (← scalar (floatScalar er))),
   vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTDQ2PH
     return .simdConvert (.packed (.fromInt .signed .b32 .half) (← unary (floatSource er))),
   vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTQQ2PH
     return .simdConvert (.packed (.fromInt .signed .b64 .half) (← unary (floatSource er))),
   vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2DQ
     return .simdConvert (.packed (.toInt .rounded .half .signed .b32) (← unary (floatSource er))),
   vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTTPH2DQ
     return .simdConvert
       (.packed (.toInt .truncated .half .signed .b32) (← unary (floatSource sae))),
   vector .np 0x055C [evex16] do  -- VSUBPH
     return .simdFloat (.packed .sub .half (← packed (floatSource er))),
   bfloat16Op .p66 0x055C do  -- VSUBBF16
     return .simdFloat (.packed .sub .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x055C [evexScalar16] do  -- VSUBSH
     return .simdFloat (.scalar .sub .half (← scalar (floatScalar er))),
   vector .np 0x055D [evex16] do  -- VMINPH
     return .simdFloat (.packed .min .half (← packed (floatSource sae))),
   bfloat16Op .p66 0x055D do  -- VMINBF16
     return .simdFloat (.packed .min .bfloat16 (← packed (floatSource sae))),
   vector .pF3 0x055D [evexScalar16] do  -- VMINSH
     return .simdFloat (.scalar .min .half (← scalar (floatScalar sae))),
   vector .np 0x055E [evex16] do  -- VDIVPH
     return .simdFloat (.packed .div .half (← packed (floatSource er))),
   bfloat16Op .p66 0x055E do  -- VDIVBF16
     return .simdFloat (.packed .div .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x055E [evexScalar16] do  -- VDIVSH
     return .simdFloat (.scalar .div .half (← scalar (floatScalar er))),
   vector .np 0x055F [evex16] do  -- VMAXPH
     return .simdFloat (.packed .max .half (← packed (floatSource sae))),
   bfloat16Op .p66 0x055F do  -- VMAXBF16
     return .simdFloat (.packed .max .bfloat16 (← packed (floatSource sae))),
   vector .pF3 0x055F [evexScalar16] do  -- VMAXSH
     return .simdFloat (.scalar .max .half (← scalar (floatScalar sae)))]

def row056x : List Line :=
  [given [.avx10v2] <| vector .np 0x0568 [evex [.avx10] .w0 (.full 2)] do  -- VCVTTPH2IBS
     return .simdConvert (.packed (.toByte .truncated .half .signed) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x0568 [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2IBS
