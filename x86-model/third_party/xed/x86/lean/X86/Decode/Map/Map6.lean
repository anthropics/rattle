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
public import X86.Decode.Field

/-! EVEX map 6.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row061x : List Line :=
  [vector .np 0x0613 [evexScalar16] do  -- VCVTSH2SS
     return .simdConvert (.scalar .half .single (← scalar (floatScalar sae))),
   vector .p66 0x0613 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2PSX
     return .simdConvert (.packed (.float .half .single) (← unary (floatSource sae)))]

def row062x : List Line :=
  [bfloat16Op .np 0x062C do  -- VSCALEFBF16
     return .simdMath (.binaryPacked .scalef .bfloat16 (← packed (floatSource er))),
   vector .p66 0x062C [evex16] do  -- VSCALEFPH
     return .simdMath (.binaryPacked .scalef .half (← packed (floatSource er))),
   vector .p66 0x062D [evexScalar16] do  -- VSCALEFSH
     return .simdMath (.binaryScalar .scalef .half (← scalar (floatScalar er)))]

def row064x : List Line :=
  [bfloat16Op .np 0x0642 do  -- VGETEXPBF16
     return .simdMath (.unaryPacked .getexp .bfloat16 (← unary (floatSource sae))),
   vector .p66 0x0642 [evex16] do  -- VGETEXPPH
     return .simdMath (.unaryPacked .getexp .half (← unary (floatSource sae))),
   vector .p66 0x0643 [evexScalar16] do  -- VGETEXPSH
     return .simdMath (.unaryScalar .getexp .half (← scalar (floatScalar sae))),
   bfloat16Op .np 0x064C do  -- VRCPBF16
     return .simdMath (.fineEstimatePacked .rcp .bfloat16 (← unary vecSource)),
   vector .p66 0x064C [evex16] do  -- VRCPPH
     return .simdMath (.fineEstimatePacked .rcp .half (← unary vecSource)),
   vector .p66 0x064D [evexScalar16] do  -- VRCPSH
     return .simdMath (.fineEstimateScalar .rcp .half (← scalar vecMem)),
   bfloat16Op .np 0x064E do  -- VRSQRTBF16
     return .simdMath (.fineEstimatePacked .rsqrt .bfloat16 (← unary vecSource)),
   vector .p66 0x064E [evex16] do  -- VRSQRTPH
     return .simdMath (.fineEstimatePacked .rsqrt .half (← unary vecSource)),
   vector .p66 0x064F [evexScalar16] do  -- VRSQRTSH
     return .simdMath (.fineEstimateScalar .rsqrt .half (← scalar vecMem))]

def row065x : List Line :=
  [vector .pF3 0x0656 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFMADDCPH
     return .simdFloat (.complexPacked .vfmaddc (← packed (floatSource er))),
   vector .pF2 0x0656 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFCMADDCPH
     return .simdFloat (.complexPacked .vfcmaddc (← packed (floatSource er))),
   vector .pF3 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFMADDCSH
     return .simdFloat (.complexScalar .vfmaddc (← scalar (floatScalar er))),
   vector .pF2 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFCMADDCSH
     return .simdFloat (.complexScalar .vfcmaddc (← scalar (floatScalar er)))]

def row068x : List Line :=
  [vector .np 0x0680 [evex256Up [.avx512Bmm] .w0 .fullMem] do  -- VBMACOR16X16X16
     return .simdInt (.vbmac .or (← unmasked)),
   vector .np 0x0680 [evex256Up [.avx512Bmm] .w1 .fullMem] do  -- VBMACXOR16X16X16
     return .simdInt (.vbmac .xor (← unmasked)),
   vector .np 0x0681 [evex [.avx512Bmm] .w0 .fullMem] do  -- VBITREVB
     return .simdInt (.unary .vbitrev .b8 (.vec (← unary vecSource)))]

def row069x : List Line :=
  [vector .p66 0x0696 [evex16] do  -- VFMADDSUB132PH
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .half (← packed (floatSource er))),
   vector .p66 0x0697 [evex16] do  -- VFMSUBADD132PH
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .half (← packed (floatSource er))),
   bfloat16Op .np 0x0698 do  -- VFMADD132BF16
     return .simdFloat (.fmaPacked .fmadd .o132 .bfloat16 (← packed (floatSource er))),
   vector .p66 0x0698 [evex16] do  -- VFMADD132PH
     return .simdFloat (.fmaPacked .fmadd .o132 .half (← packed (floatSource er))),
   vector .p66 0x0699 [evexScalar16] do  -- VFMADD132SH
