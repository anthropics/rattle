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

public import X86.Encode.SimdField

/-! Forms of conversions between number formats.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def floatRoundingTo : IeeePrecision → IeeePrecision → Rounding → Operands
  | .half, _ | .single, .double => sae
  | _, _ => er

def intRounding : Size16Up → IeeePrecision → Rounding → Operands
  | .b32, .double => ignoredEr
  | _, _ => er

def fractionRounding : Fraction → Rounding → Operands
  | .rounded => er
  | .truncated => sae

def byteRounding : Fraction → Precision → Rounding → Operands
  | .rounded, .bfloat16 => noEr
  | .truncated, .bfloat16 => bf16Sae
  | fraction, _ => fractionRounding fraction

def floatToFloat (x : List Operands) : IeeePrecision → IeeePrecision → List Form
  | .half, .single => vector .p66 0x0613 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2PSX
  | .half, .double => vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2PD
  | .single, .half => vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTPS2PHX
  | .single, .double =>  -- CVTPS2PD
    vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
  | .double, .half => vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTPD2PH
  | .double, .single => vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] x  -- CVTPD2PS
  | _, _ => []

def intToFloat (x : List Operands) : Sign → Size16Up → IeeePrecision → List Form
  | .unsigned, .b16, .half => vector .pF2 0x057D [evex16] x  -- VCVTUW2PH
  | .unsigned, .b32, .half => vector .pF2 0x057A [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTUDQ2PH
  | .unsigned, .b32, .single => vector .pF2 0x0F7A [evex32] x  -- VCVTUDQ2PS
  | .unsigned, .b32, .double => vector .pF3 0x0F7A [evex [] .w0 (.half 4)] x  -- VCVTUDQ2PD
  | .unsigned, .b64, .half => vector .pF2 0x057A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTUQQ2PH
  | .unsigned, .b64, .single => vector .pF2 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PS
  | .unsigned, .b64, .double => vector .pF3 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PD
  | .signed, .b16, .half => vector .pF3 0x057D [evex16] x  -- VCVTW2PH
  | .signed, .b32, .half => vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTDQ2PH
  | .signed, .b32, .single => vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTDQ2PS
  | .signed, .b32, .double =>  -- CVTDQ2PD
    vector .pF3 0x0FE6 [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
  | .signed, .b64, .half => vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTQQ2PH
  | .signed, .b64, .single => vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PS
  | .signed, .b64, .double => vector .pF3 0x0FE6 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PD
  | _, _, _ => []

def roundedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
  | .half, .unsigned, .b16 => vector .np 0x057D [evex16] x  -- VCVTPH2UW
  | .half, .unsigned, .b32 => vector .np 0x0579 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2UDQ
  | .half, .unsigned, .b64 =>  -- VCVTPH2UQQ
    vector .p66 0x0579 [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .half, .signed, .b16 => vector .p66 0x057D [evex16] x  -- VCVTPH2W
  | .half, .signed, .b32 => vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2DQ
  | .half, .signed, .b64 => vector .p66 0x057B [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2QQ
  | .single, .unsigned, .b32 => vector .np 0x0F79 [evex32] x  -- VCVTPS2UDQ
  | .single, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2UQQ
  | .single, .signed, .b32 => vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTPS2DQ
  | .single, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2QQ
  | .double, .unsigned, .b32 => vector .np 0x0F79 [evex64] x  -- VCVTPD2UDQ
  | .double, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2UQQ
  | .double, .signed, .b32 => vector .pF2 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTPD2DQ
  | .double, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2QQ
  | _, _, _ => []

def truncatedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
  | .half, .unsigned, .b16 => vector .np 0x057C [evex16] x  -- VCVTTPH2UW
  | .half, .unsigned, .b32 => vector .np 0x0578 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2UDQ
  | .half, .unsigned, .b64 =>  -- VCVTTPH2UQQ
    vector .p66 0x0578 [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .half, .signed, .b16 => vector .p66 0x057C [evex16] x  -- VCVTTPH2W
  | .half, .signed, .b32 => vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2DQ
  | .half, .signed, .b64 =>  -- VCVTTPH2QQ
    vector .p66 0x057A [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .single, .unsigned, .b32 => vector .np 0x0F78 [evex32] x  -- VCVTTPS2UDQ
  | .single, .unsigned, .b64 =>  -- VCVTTPS2UQQ
    vector .p66 0x0F78 [evex [.avx512dq] .w0 (.half 4)] x
  | .single, .signed, .b32 => vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTTPS2DQ
  | .single, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTTPS2QQ
  | .double, .unsigned, .b32 => vector .np 0x0F78 [evex64] x  -- VCVTTPD2UDQ
  | .double, .unsigned, .b64 =>  -- VCVTTPD2UQQ
    vector .p66 0x0F78 [evex [.avx512dq] .w1 (.full 8)] x
  | .double, .signed, .b32 => vector .p66 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTTPD2DQ
  | .double, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTTPD2QQ
  | _, _, _ => []

def avx10v2Op (p : MandatoryPrefix) (code : Nat) (w : WBit) (t : TupleType) :
    List Operands → List Form :=
  vectorIf [.avx10v2] p code [evex [.avx10] w t]

def toSaturated (x : List Operands) : SsePrecision → Sign → Size32Up → List Form
  | .single, .unsigned, .b32 => avx10v2Op .np 0x056C .w0 (.full 4) x  -- VCVTTPS2UDQS
  | .single, .unsigned, .b64 => avx10v2Op .p66 0x056C .w0 (.half 4) x  -- VCVTTPS2UQQS
  | .single, .signed, .b32 => avx10v2Op .np 0x056D .w0 (.full 4) x  -- VCVTTPS2DQS
  | .single, .signed, .b64 => avx10v2Op .p66 0x056D .w0 (.half 4) x  -- VCVTTPS2QQS
  | .double, .unsigned, .b32 => avx10v2Op .np 0x056C .w1 (.full 8) x  -- VCVTTPD2UDQS
  | .double, .unsigned, .b64 => avx10v2Op .p66 0x056C .w1 (.full 8) x  -- VCVTTPD2UQQS
  | .double, .signed, .b32 => avx10v2Op .np 0x056D .w1 (.full 8) x  -- VCVTTPD2DQS
  | .double, .signed, .b64 => avx10v2Op .p66 0x056D .w1 (.full 8) x  -- VCVTTPD2QQS

def toByte (x : List Operands) : Fraction → Precision → Sign → List Form
  | .rounded, .half, .unsigned => avx10v2Op .np 0x056B .w0 (.full 2) x  -- VCVTPH2IUBS
  | .rounded, .half, .signed => avx10v2Op .np 0x0569 .w0 (.full 2) x  -- VCVTPH2IBS
  | .rounded, .single, .unsigned => avx10v2Op .p66 0x056B .w0 (.full 4) x  -- VCVTPS2IUBS
  | .rounded, .single, .signed => avx10v2Op .p66 0x0569 .w0 (.full 4) x  -- VCVTPS2IBS
  | .rounded, .bfloat16, .unsigned => avx10v2Op .pF2 0x056B .w0 (.full 2) x  -- VCVTBF162IUBS
  | .rounded, .bfloat16, .signed => avx10v2Op .pF2 0x0569 .w0 (.full 2) x  -- VCVTBF162IBS
  | .truncated, .half, .unsigned => avx10v2Op .np 0x056A .w0 (.full 2) x  -- VCVTTPH2IUBS
