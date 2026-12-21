

























    fixupimmPacked [packed (floatSource sae) x, imm8 raises] p
    fixupimmScalar [scalar (floatScalar sae) x, imm8 raises] p
    fpclassPacked [length l, mergeMask k, maskReg dst, vecSource src, imm8 classes] p
    fpclassScalar [mergeMask k, maskReg dst, vecMem src, imm8 classes] p
    getmantPacked [unary (floatSource sae) x, getmantOp interval sign negatives] p
    getmantScalar [scalar (floatScalar sae) x, getmantOp interval sign negatives] p
    minmaxPacked [packed (floatSource sae) x, minmaxOp o sign rule] p
    minmaxScalar [scalar (floatScalar sae) x, minmaxOp o sign rule] p
    vector .pF3 0x0F52 [sse [.sse], vexAvx] [scalar invalid x]
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w0 (.bytes 4)] x
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w1 (.bytes 8)] x
    vectorIf [.avx10v2] .pF2 0x0F3A52 [evexWhen .avx10v2 .w0 (.full 2)] (needing .noRounding :: x)
  | .bfloat16 =>  -- VMINMAXBF16
  | .bfloat16 => bfloat16Op .np 0x062C x  -- VSCALEFBF16
  | .bfloat16 => bfloat16Op .np 0x0642 x  -- VGETEXPBF16
  | .bfloat16 => bfloat16Op .pF2 0x0F3A08 x  -- VRNDSCALEBF16
  | .bfloat16 => bfloat16Op .pF2 0x0F3A26 x  -- VGETMANTBF16
  | .bfloat16 => bfloat16Op .pF2 0x0F3A56 x  -- VREDUCEBF16
  | .bfloat16 => bfloat16Op .pF2 0x0F3A66 x  -- VFPCLASSBF16
  | .binaryPacked (.fixupimm raises) p x =>
  | .binaryPacked (.minmax o sign rule) p x =>
  | .binaryPacked (.range o sign) p x => rangePacked [packed (floatSource sae) x, rangeOp o sign] p
  | .binaryPacked .scalef p x => scalefPacked [packed (floatSource er) x] p
  | .binaryScalar (.fixupimm raises) p x =>
  | .binaryScalar (.minmax o sign rule) p x =>
  | .binaryScalar (.range o sign) p x => rangeScalar [scalar (floatScalar sae) x, rangeOp o sign] p
  | .binaryScalar .scalef p x => scalefScalar [scalar (floatScalar er) x] p
  | .double =>  -- VMINMAXSD
  | .double => vector .p66 0x0F382C [evex64] x  -- VSCALEFPD
  | .double => vector .p66 0x0F382D [evexScalar64] x  -- VSCALEFSD
  | .double => vector .p66 0x0F3842 [evex64] x  -- VGETEXPPD
  | .double => vector .p66 0x0F3843 [evexScalar64] x  -- VGETEXPSD
  | .double => vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] x  -- ROUNDPD VRNDSCALEPD
  | .double => vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexScalar64] x  -- ROUNDSD VRNDSCALESD
  | .double => vector .p66 0x0F3A26 [evex64] x  -- VGETMANTPD
  | .double => vector .p66 0x0F3A27 [evexScalar64] x  -- VGETMANTSD
  | .double => vector .p66 0x0F3A50 [evex [.avx512dq] .w1 (.full 8)] x  -- VRANGEPD
  | .double => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VRANGESD
  | .double => vector .p66 0x0F3A54 [evex64] x  -- VFIXUPIMMPD
  | .double => vector .p66 0x0F3A55 [evexScalar64] x  -- VFIXUPIMMSD
  | .double => vector .p66 0x0F3A56 [evex [.avx512dq] .w1 (.full 8)] x  -- VREDUCEPD
  | .double => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VREDUCESD
  | .double => vector .p66 0x0F3A66 [evex [.avx512dq] .w1 (.full 8)] x  -- VFPCLASSPD
  | .double => vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VFPCLASSSD
  | .double => vectorIf [.avx10v2] .p66 0x0F3A52 [evex [.avx10] .w1 (.full 8)] x  -- VMINMAXPD
  | .estimatePacked .rcp x => vector .np 0x0F53 [sse [.sse], vexAvx] [unary invalid x]  -- RCPPS
  | .estimatePacked .rsqrt x => vector .np 0x0F52 [sse [.sse], vexAvx] [unary invalid x]  -- RSQRTPS
  | .estimateScalar .rcp x => vector .pF3 0x0F53 [sse [.sse], vexAvx] [scalar invalid x]  -- RCPSS
  | .estimateScalar .rsqrt x =>  -- RSQRTSS
  | .fineEstimatePacked o p x => fineEstimatePacked [unary vecSource x] o p
  | .fineEstimateScalar o p x => fineEstimateScalar [scalar vecMem x] o p
  | .fpclassPacked p l k dst src classes =>
  | .fpclassScalar p k dst src classes =>
  | .half => vector .np 0x0F3A08 [evex16] x  -- VRNDSCALEPH
  | .half => vector .np 0x0F3A0A [evexScalar16] x  -- VRNDSCALESH
  | .half => vector .np 0x0F3A26 [evex16] x  -- VGETMANTPH
  | .half => vector .np 0x0F3A27 [evexScalar16] x  -- VGETMANTSH
  | .half => vector .np 0x0F3A56 [evex16] x  -- VREDUCEPH
  | .half => vector .np 0x0F3A57 [evexScalar16] x  -- VREDUCESH
  | .half => vector .np 0x0F3A66 [evex16] x  -- VFPCLASSPH
  | .half => vector .np 0x0F3A67 [evexScalar16] x  -- VFPCLASSSH
  | .half => vector .p66 0x062C [evex16] x  -- VSCALEFPH
  | .half => vector .p66 0x062D [evexScalar16] x  -- VSCALEFSH
  | .half => vector .p66 0x0642 [evex16] x  -- VGETEXPPH
  | .half => vector .p66 0x0643 [evexScalar16] x  -- VGETEXPSH
  | .half => vectorIf [.avx10v2] .np 0x0F3A52 [evex16] x  -- VMINMAXPH
  | .half => vectorIf [.avx10v2] .np 0x0F3A53 [evexScalar16] x  -- VMINMAXSH
  | .rcp, .bfloat16 => bfloat16Op .np 0x064C x  -- VRCPBF16
  | .rcp, .double => vector .p66 0x0F384C [evex64] x  -- VRCP14PD
  | .rcp, .double => vector .p66 0x0F384D [evexScalar64] x  -- VRCP14SD
  | .rcp, .half => vector .p66 0x064C [evex16] x  -- VRCPPH
  | .rcp, .half => vector .p66 0x064D [evexScalar16] x  -- VRCPSH
  | .rcp, .single => vector .p66 0x0F384C [evex32] x  -- VRCP14PS
  | .rcp, .single => vector .p66 0x0F384D [evexScalar32] x  -- VRCP14SS
  | .rsqrt, .bfloat16 => bfloat16Op .np 0x064E x  -- VRSQRTBF16
  | .rsqrt, .double => vector .p66 0x0F384E [evex64] x  -- VRSQRT14PD
  | .rsqrt, .double => vector .p66 0x0F384F [evexScalar64] x  -- VRSQRT14SD
  | .rsqrt, .half => vector .p66 0x064E [evex16] x  -- VRSQRTPH
  | .rsqrt, .half => vector .p66 0x064F [evexScalar16] x  -- VRSQRTSH
  | .rsqrt, .single => vector .p66 0x0F384E [evex32] x  -- VRSQRT14PS
  | .rsqrt, .single => vector .p66 0x0F384F [evexScalar32] x  -- VRSQRT14SS
  | .single =>  -- VMINMAXSS
  | .single => vector .p66 0x0F382C [evex32] x  -- VSCALEFPS
  | .single => vector .p66 0x0F382D [evexScalar32] x  -- VSCALEFSS
  | .single => vector .p66 0x0F3842 [evex32] x  -- VGETEXPPS
  | .single => vector .p66 0x0F3843 [evexScalar32] x  -- VGETEXPSS
  | .single => vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] x  -- ROUNDPS VRNDSCALEPS
  | .single => vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexScalar32] x  -- ROUNDSS VRNDSCALESS
  | .single => vector .p66 0x0F3A26 [evex32] x  -- VGETMANTPS
  | .single => vector .p66 0x0F3A27 [evexScalar32] x  -- VGETMANTSS
  | .single => vector .p66 0x0F3A50 [evex [.avx512dq] .w0 (.full 4)] x  -- VRANGEPS
  | .single => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VRANGESS
  | .single => vector .p66 0x0F3A54 [evex32] x  -- VFIXUPIMMPS
  | .single => vector .p66 0x0F3A55 [evexScalar32] x  -- VFIXUPIMMSS
  | .single => vector .p66 0x0F3A56 [evex [.avx512dq] .w0 (.full 4)] x  -- VREDUCEPS
  | .single => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VREDUCESS
  | .single => vector .p66 0x0F3A66 [evex [.avx512dq] .w0 (.full 4)] x  -- VFPCLASSPS
  | .single => vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VFPCLASSSS
  | .single => vectorIf [.avx10v2] .p66 0x0F3A52 [evex [.avx10] .w0 (.full 4)] x  -- VMINMAXPS
  | .unaryPacked (.getmant interval sign negatives) p x =>
  | .unaryPacked (.reduce g) p x => reducePacked [unary (floatSource sae) x, grid p g] p
  | .unaryPacked (.round g) p x => roundPacked [unary (floatSource sae) x, grid p g] p
  | .unaryPacked .getexp p x => getexpPacked [unary (floatSource sae) x] p
  | .unaryScalar (.getmant interval sign negatives) p x =>
  | .unaryScalar (.reduce g) p x => reduceScalar [scalar (floatScalar sae) x, grid p.precision g] p
  | .unaryScalar (.round g) p x => roundScalar [scalar (floatScalar sae) x, grid p.precision g] p
  | .unaryScalar .getexp p x => getexpScalar [scalar (floatScalar sae) x] p
  | _ => []
  | _ => []
  | _ => []
  | _ => []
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
/-! Forms of rounding, scaling, decomposition, selection, classification and estimates.
@[expose] public section
def fineEstimatePacked (x : List Operands) : EstimateOp → Precision → List Form
def fineEstimateScalar (x : List Operands) : EstimateOp → IeeePrecision → List Form
def fixupimmPacked (x : List Operands) : Precision → List Form
def fixupimmScalar (x : List Operands) : IeeePrecision → List Form
def fpclassPacked (x : List Operands) : Precision → List Form
def fpclassScalar (x : List Operands) : IeeePrecision → List Form
def getexpPacked (x : List Operands) : Precision → List Form
def getexpScalar (x : List Operands) : IeeePrecision → List Form
def getmantPacked (x : List Operands) : Precision → List Form
def getmantScalar (x : List Operands) : IeeePrecision → List Form
def minmaxPacked (x : List Operands) : Precision → List Form
def minmaxScalar (x : List Operands) : IeeePrecision → List Form
def rangePacked (x : List Operands) : Precision → List Form
def rangeScalar (x : List Operands) : IeeePrecision → List Form
def reducePacked (x : List Operands) : Precision → List Form
def reduceScalar (x : List Operands) : IeeePrecision → List Form
def roundPacked (x : List Operands) : Precision → List Form
def roundScalar (x : List Operands) : IeeePrecision → List Form
def scalefPacked (x : List Operands) : Precision → List Form
def scalefScalar (x : List Operands) : IeeePrecision → List Form
def simdMathForms : SimdMath → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SimdField
