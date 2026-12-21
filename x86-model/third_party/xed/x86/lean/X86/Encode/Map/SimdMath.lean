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

/-! Forms of rounding, scaling, decomposition, selection, classification and estimates.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def roundScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A0A [evexScalar16] x  -- VRNDSCALESH
  | .single => vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexScalar32] x  -- ROUNDSS VRNDSCALESS
  | .double => vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexScalar64] x  -- ROUNDSD VRNDSCALESD

def reduceScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A57 [evexScalar16] x  -- VREDUCESH
  | .single => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VREDUCESS
  | .double => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VREDUCESD

def getexpScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 0x0643 [evexScalar16] x  -- VGETEXPSH
  | .single => vector .p66 0x0F3843 [evexScalar32] x  -- VGETEXPSS
  | .double => vector .p66 0x0F3843 [evexScalar64] x  -- VGETEXPSD

def getmantScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A27 [evexScalar16] x  -- VGETMANTSH
  | .single => vector .p66 0x0F3A27 [evexScalar32] x  -- VGETMANTSS
  | .double => vector .p66 0x0F3A27 [evexScalar64] x  -- VGETMANTSD

def scalefScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 0x062D [evexScalar16] x  -- VSCALEFSH
  | .single => vector .p66 0x0F382D [evexScalar32] x  -- VSCALEFSS
  | .double => vector .p66 0x0F382D [evexScalar64] x  -- VSCALEFSD

def rangeScalar (x : List Operands) : IeeePrecision → List Form
  | .single => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VRANGESS
  | .double => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VRANGESD
  | _ => []

def minmaxScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vectorIf [.avx10v2] .np 0x0F3A53 [evexScalar16] x  -- VMINMAXSH
  | .single =>  -- VMINMAXSS
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w0 (.bytes 4)] x
  | .double =>  -- VMINMAXSD
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w1 (.bytes 8)] x

def fixupimmScalar (x : List Operands) : IeeePrecision → List Form
  | .single => vector .p66 0x0F3A55 [evexScalar32] x  -- VFIXUPIMMSS
  | .double => vector .p66 0x0F3A55 [evexScalar64] x  -- VFIXUPIMMSD
  | _ => []

def roundPacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A08 [evex16] x  -- VRNDSCALEPH
  | .single => vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] x  -- ROUNDPS VRNDSCALEPS
  | .double => vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] x  -- ROUNDPD VRNDSCALEPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A08 x  -- VRNDSCALEBF16

def reducePacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A56 [evex16] x  -- VREDUCEPH
  | .single => vector .p66 0x0F3A56 [evex [.avx512dq] .w0 (.full 4)] x  -- VREDUCEPS
  | .double => vector .p66 0x0F3A56 [evex [.avx512dq] .w1 (.full 8)] x  -- VREDUCEPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A56 x  -- VREDUCEBF16

def getexpPacked (x : List Operands) : Precision → List Form
  | .half => vector .p66 0x0642 [evex16] x  -- VGETEXPPH
  | .single => vector .p66 0x0F3842 [evex32] x  -- VGETEXPPS
  | .double => vector .p66 0x0F3842 [evex64] x  -- VGETEXPPD
  | .bfloat16 => bfloat16Op .np 0x0642 x  -- VGETEXPBF16

def getmantPacked (x : List Operands) : Precision → List Form
