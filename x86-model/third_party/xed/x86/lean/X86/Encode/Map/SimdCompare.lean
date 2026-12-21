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

/-! Forms of comparisons of integer lanes and strings.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def pcmpeq (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F74 [sinceMmx] x  -- PCMPEQB
  | .b16 => vector .p66 0x0F75 [sinceMmx] x  -- PCMPEQW
  | .b32 => vector .p66 0x0F76 [sinceMmx] x  -- PCMPEQD
  | .b64 => vector .p66 0x0F3829 [sinceSse41] x  -- PCMPEQQ

def pcmpgt (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F64 [sinceMmx] x  -- PCMPGTB
  | .b16 => vector .p66 0x0F65 [sinceMmx] x  -- PCMPGTW
  | .b32 => vector .p66 0x0F66 [sinceMmx] x  -- PCMPGTD
  | .b64 => vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] x  -- PCMPGTQ

def fixedTest (x : List Operands) : IntPredicate → Size → List Form
  | .equal, .b8 => vector .p66 0x0F74 [evexBw] x  -- VPCMPEQB
  | .equal, .b16 => vector .p66 0x0F75 [evexBw] x  -- VPCMPEQW
  | .equal, .b32 => vector .p66 0x0F76 [evex32] x  -- VPCMPEQD
  | .equal, .b64 => vector .p66 0x0F3829 [evex64] x  -- VPCMPEQQ
  | .greater, .b8 => vector .p66 0x0F64 [evexBw] x  -- VPCMPGTB
  | .greater, .b16 => vector .p66 0x0F65 [evexBw] x  -- VPCMPGTW
  | .greater, .b32 => vector .p66 0x0F66 [evex32] x  -- VPCMPGTD
  | .greater, .b64 => vector .p66 0x0F3837 [evex64] x  -- VPCMPGTQ
  | .overlap, .b8 => vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] x  -- VPTESTMB
  | .overlap, .b16 => vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] x  -- VPTESTMW
  | .overlap, .b32 => vector .p66 0x0F3827 [evex32] x  -- VPTESTMD
