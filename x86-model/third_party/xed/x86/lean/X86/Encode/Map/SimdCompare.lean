












      (x ++ [opSize32or64 sz, strControl c])
      [length l, maskPair pair, vvvvVec left, vecSource right]
      [length l, maskPair pair, vvvvVec left, vecSource right]
    fixedTest [maskOperands vecSource x] q lane ++
    vector .p66 (0x0F3A60 + indexBit c.output) [sse [.sse42], vexAvx128]
    vector .p66 (0x0F3A62 + indexBit c.output) [sse [.sse42], vexAvx128] (x ++ [strControl c])
    vector .p66 0x0F380E [vex [.avx] .w0] [vexLength l, vecReg left, vecMem right]
    vector .p66 0x0F380F [vex [.avx] .w0] [vexLength l, vecReg left, vecMem right]
    vector .p66 0x0F3817 [sse [.sse41], vexAvx] [form invalid f, vecReg left, vecMem right]
    vector .p66 0x0F38C4 [evex [.avx512cd] .w0 (.full 4)] [unary vecSource x]
    vector .p66 0x0F38C4 [evex [.avx512cd] .w1 (.full 8)] [unary vecSource x]
    vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w0 (.full 4)]
    vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w1 (.full 8)]
    vpcmp [maskOperands vecSource x, signedPredicate q] lane ++
    vpcmpu [maskOperands vecSource x, unsignedPredicate q] lane
  | .b16 => vector .p66 0x0F3A3E [evex [.avx512bw] .w1 .fullMem] x  -- VPCMPUW
  | .b16 => vector .p66 0x0F3A3F [evex [.avx512bw] .w1 .fullMem] x  -- VPCMPW
  | .b16 => vector .p66 0x0F65 [sinceMmx] x  -- PCMPGTW
  | .b16 => vector .p66 0x0F75 [sinceMmx] x  -- PCMPEQW
  | .b32 => vector .p66 0x0F3A1E [evex32] x  -- VPCMPUD
  | .b32 => vector .p66 0x0F3A1F [evex32] x  -- VPCMPD
  | .b32 => vector .p66 0x0F66 [sinceMmx] x  -- PCMPGTD
  | .b32 => vector .p66 0x0F76 [sinceMmx] x  -- PCMPEQD
  | .b64 => vector .p66 0x0F3829 [sinceSse41] x  -- PCMPEQQ
  | .b64 => vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] x  -- PCMPGTQ
  | .b64 => vector .p66 0x0F3A1E [evex64] x  -- VPCMPUQ
  | .b64 => vector .p66 0x0F3A1F [evex64] x  -- VPCMPQ
  | .b8 => vector .p66 0x0F3A3E [evex [.avx512bw] .w0 .fullMem] x  -- VPCMPUB
  | .b8 => vector .p66 0x0F3A3F [evex [.avx512bw] .w0 .fullMem] x  -- VPCMPB
  | .b8 => vector .p66 0x0F64 [sinceMmx] x  -- PCMPGTB
  | .b8 => vector .p66 0x0F74 [sinceMmx] x  -- PCMPEQB
  | .bitMask | .charMask => 0  -- PCMPESTRM PCMPISTRM
  | .disjoint, .b16 => vector .pF3 0x0F3826 [evex [.avx512bw] .w1 .fullMem] x  -- VPTESTNMW
  | .disjoint, .b32 => vector .pF3 0x0F3827 [evex32] x  -- VPTESTNMD
  | .disjoint, .b64 => vector .pF3 0x0F3827 [evex64] x  -- VPTESTNMQ
  | .disjoint, .b8 => vector .pF3 0x0F3826 [evex [.avx512bw] .w0 .fullMem] x  -- VPTESTNMB
  | .equal, .b16 => vector .p66 0x0F75 [evexBw] x  -- VPCMPEQW
  | .equal, .b32 => vector .p66 0x0F76 [evex32] x  -- VPCMPEQD
  | .equal, .b64 => vector .p66 0x0F3829 [evex64] x  -- VPCMPEQQ
  | .equal, .b8 => vector .p66 0x0F74 [evexBw] x  -- VPCMPEQB
  | .explicit sz =>
  | .firstIndex | .lastIndex => 1  -- PCMPESTRI PCMPISTRI
  | .greater, .b16 => vector .p66 0x0F65 [evexBw] x  -- VPCMPGTW
  | .greater, .b32 => vector .p66 0x0F66 [evex32] x  -- VPCMPGTD
  | .greater, .b64 => vector .p66 0x0F3837 [evex64] x  -- VPCMPGTQ
  | .greater, .b8 => vector .p66 0x0F64 [evexBw] x  -- VPCMPGTB
  | .implicit =>
  | .overlap, .b16 => vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] x  -- VPTESTMW
  | .overlap, .b32 => vector .p66 0x0F3827 [evex32] x  -- VPTESTMD
  | .overlap, .b64 => vector .p66 0x0F3827 [evex64] x  -- VPTESTMQ
  | .overlap, .b8 => vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] x  -- VPTESTMB
  | .pcmpeq lane x => pcmpeq [orMmx (packed invalid) x] lane
  | .pcmpgt lane x => pcmpgt [orMmx (packed invalid) x] lane
  | .pcmpstr e left right c => pcmpstr [encoding e, vecReg left, vecMem right] c c.length
  | .ptest f left right =>
  | .vp2intersect .b32 l pair left right =>  -- VP2INTERSECTD
  | .vp2intersect .b64 l pair left right =>  -- VP2INTERSECTQ
  | .vpcmp q lane x =>
  | .vpconflict .b32 x =>  -- VPCONFLICTD
  | .vpconflict .b64 x =>  -- VPCONFLICTQ
  | .vtest .b32 l left right =>  -- VTESTPS
  | .vtest .b64 l left right =>  -- VTESTPD
  | _, _ => []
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
/-! Forms of comparisons of integer lanes and strings.
@[expose] public section
def fixedTest (x : List Operands) : IntPredicate → Size → List Form
def indexBit : StrOutput → Nat
def pcmpeq (x : List Operands) : Size → List Form
def pcmpgt (x : List Operands) : Size → List Form
def pcmpstr (x : List Operands) (c : StrCompare) : StrLength → List Form
def simdCompareForms : SimdCompare → List Form
def vpcmp (x : List Operands) : Size → List Form
def vpcmpu (x : List Operands) : Size → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SimdField
