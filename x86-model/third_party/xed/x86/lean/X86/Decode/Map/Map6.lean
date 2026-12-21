














     return .simdConvert (.packed (.float .half .single) (← unary (floatSource sae)))]
     return .simdConvert (.scalar .half .single (← scalar (floatScalar sae))),
     return .simdFloat (.complexPacked .vfcmaddc (← packed (floatSource er))),
     return .simdFloat (.complexPacked .vfcmulc (← packed (floatSource er))),
     return .simdFloat (.complexPacked .vfmaddc (← packed (floatSource er))),
     return .simdFloat (.complexPacked .vfmulc (← packed (floatSource er))),
     return .simdFloat (.complexScalar .vfcmaddc (← scalar (floatScalar er)))]
     return .simdFloat (.complexScalar .vfcmulc (← scalar (floatScalar er)))]
     return .simdFloat (.complexScalar .vfmaddc (← scalar (floatScalar er))),
     return .simdFloat (.complexScalar .vfmulc (← scalar (floatScalar er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmaddsub .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaAlternating .fmsubadd .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o132 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o213 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o231 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmadd .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o132 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o213 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o231 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fmsub .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o132 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o213 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o231 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmadd .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o132 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o132 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o213 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o213 .half (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o231 .bfloat16 (← packed (floatSource er))),
     return .simdFloat (.fmaPacked .fnmsub .o231 .half (← packed (floatSource er))),
     return .simdFloat (.fmaScalar .fmadd .o132 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o213 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmadd .o231 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o132 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o213 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fmsub .o231 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o132 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o213 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmadd .o231 .half (← scalar (floatScalar er))),
     return .simdFloat (.fmaScalar .fnmsub .o132 .half (← scalar (floatScalar er)))]
     return .simdFloat (.fmaScalar .fnmsub .o213 .half (← scalar (floatScalar er)))]
     return .simdFloat (.fmaScalar .fnmsub .o231 .half (← scalar (floatScalar er)))]
     return .simdInt (.unary .vbitrev .b8 (.vec (← unary vecSource)))]
     return .simdInt (.vbmac .or (← unmasked)),
     return .simdInt (.vbmac .xor (← unmasked)),
     return .simdMath (.binaryPacked .scalef .bfloat16 (← packed (floatSource er))),
     return .simdMath (.binaryPacked .scalef .half (← packed (floatSource er))),
     return .simdMath (.binaryScalar .scalef .half (← scalar (floatScalar er)))]
     return .simdMath (.fineEstimatePacked .rcp .bfloat16 (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rcp .half (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rsqrt .bfloat16 (← unary vecSource)),
     return .simdMath (.fineEstimatePacked .rsqrt .half (← unary vecSource)),
     return .simdMath (.fineEstimateScalar .rcp .half (← scalar vecMem)),
     return .simdMath (.fineEstimateScalar .rsqrt .half (← scalar vecMem))]
     return .simdMath (.unaryPacked .getexp .bfloat16 (← unary (floatSource sae))),
     return .simdMath (.unaryPacked .getexp .half (← unary (floatSource sae))),
     return .simdMath (.unaryScalar .getexp .half (← scalar (floatScalar sae))),
   bfloat16Op .np 0x064C do  -- VRCPBF16
   bfloat16Op .np 0x064E do  -- VRSQRTBF16
   bfloat16Op .np 0x0698 do  -- VFMADD132BF16
   bfloat16Op .np 0x069A do  -- VFMSUB132BF16
   bfloat16Op .np 0x069C do  -- VFNMADD132BF16
   bfloat16Op .np 0x069E do  -- VFNMSUB132BF16
   bfloat16Op .np 0x06A8 do  -- VFMADD213BF16
   bfloat16Op .np 0x06AA do  -- VFMSUB213BF16
   bfloat16Op .np 0x06AC do  -- VFNMADD213BF16
   bfloat16Op .np 0x06AE do  -- VFNMSUB213BF16
   bfloat16Op .np 0x06B8 do  -- VFMADD231BF16
   bfloat16Op .np 0x06BA do  -- VFMSUB231BF16
   bfloat16Op .np 0x06BC do  -- VFNMADD231BF16
   bfloat16Op .np 0x06BE do  -- VFNMSUB231BF16
   vector .np 0x0680 [evex256Up [.avx512Bmm] .w1 .fullMem] do  -- VBMACXOR16X16X16
   vector .np 0x0681 [evex [.avx512Bmm] .w0 .fullMem] do  -- VBITREVB
   vector .p66 0x0613 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2PSX
   vector .p66 0x062C [evex16] do  -- VSCALEFPH
   vector .p66 0x062D [evexScalar16] do  -- VSCALEFSH
   vector .p66 0x0642 [evex16] do  -- VGETEXPPH
   vector .p66 0x0643 [evexScalar16] do  -- VGETEXPSH
   vector .p66 0x064C [evex16] do  -- VRCPPH
   vector .p66 0x064D [evexScalar16] do  -- VRCPSH
   vector .p66 0x064E [evex16] do  -- VRSQRTPH
   vector .p66 0x064F [evexScalar16] do  -- VRSQRTSH
   vector .p66 0x0697 [evex16] do  -- VFMSUBADD132PH
   vector .p66 0x0698 [evex16] do  -- VFMADD132PH
   vector .p66 0x0699 [evexScalar16] do  -- VFMADD132SH
   vector .p66 0x069A [evex16] do  -- VFMSUB132PH
   vector .p66 0x069B [evexScalar16] do  -- VFMSUB132SH
   vector .p66 0x069C [evex16] do  -- VFNMADD132PH
   vector .p66 0x069D [evexScalar16] do  -- VFNMADD132SH
   vector .p66 0x069E [evex16] do  -- VFNMSUB132PH
   vector .p66 0x069F [evexScalar16] do  -- VFNMSUB132SH
   vector .p66 0x06A7 [evex16] do  -- VFMSUBADD213PH
   vector .p66 0x06A8 [evex16] do  -- VFMADD213PH
   vector .p66 0x06A9 [evexScalar16] do  -- VFMADD213SH
   vector .p66 0x06AA [evex16] do  -- VFMSUB213PH
   vector .p66 0x06AB [evexScalar16] do  -- VFMSUB213SH
   vector .p66 0x06AC [evex16] do  -- VFNMADD213PH
   vector .p66 0x06AD [evexScalar16] do  -- VFNMADD213SH
   vector .p66 0x06AE [evex16] do  -- VFNMSUB213PH
   vector .p66 0x06AF [evexScalar16] do  -- VFNMSUB213SH
   vector .p66 0x06B7 [evex16] do  -- VFMSUBADD231PH
   vector .p66 0x06B8 [evex16] do  -- VFMADD231PH
   vector .p66 0x06B9 [evexScalar16] do  -- VFMADD231SH
   vector .p66 0x06BA [evex16] do  -- VFMSUB231PH
   vector .p66 0x06BB [evexScalar16] do  -- VFMSUB231SH
   vector .p66 0x06BC [evex16] do  -- VFNMADD231PH
   vector .p66 0x06BD [evexScalar16] do  -- VFNMADD231SH
   vector .p66 0x06BE [evex16] do  -- VFNMSUB231PH
   vector .p66 0x06BF [evexScalar16] do  -- VFNMSUB231SH
   vector .pF2 0x0656 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFCMADDCPH
   vector .pF2 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFCMADDCSH
   vector .pF2 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFCMULCPH
   vector .pF2 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFCMULCSH
   vector .pF3 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFMADDCSH
   vector .pF3 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VFMULCSH
  [bfloat16Op .np 0x062C do  -- VSCALEFBF16
  [bfloat16Op .np 0x0642 do  -- VGETEXPBF16
  [vector .np 0x0613 [evexScalar16] do  -- VCVTSH2SS
  [vector .np 0x0680 [evex256Up [.avx512Bmm] .w0 .fullMem] do  -- VBMACOR16X16X16
  [vector .p66 0x0696 [evex16] do  -- VFMADDSUB132PH
  [vector .p66 0x06A6 [evex16] do  -- VFMADDSUB213PH
  [vector .p66 0x06B6 [evex16] do  -- VFMADDSUB231PH
  [vector .pF3 0x0656 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFMADDCPH
  [vector .pF3 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] do  -- VFMULCPH
  row061x ++ row062x ++ row064x ++ row065x ++ row068x ++ row069x ++ row06Ax ++ row06Bx ++
  row06Dx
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
/-! EVEX map 6.
@[expose] public section
def map6Lines : List Line :=
def row061x : List Line :=
def row062x : List Line :=
def row064x : List Line :=
def row065x : List Line :=
def row068x : List Line :=
def row069x : List Line :=
def row06Ax : List Line :=
def row06Bx : List Line :=
def row06Dx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Field
public import X86.Decode.Line
