





















      [mergeMask k, maskReg dst, vvvvVec left, floatScalar sae right, floatPredicate q] p
    cmpScalarToMask
    floatLanes 0x51 [unary (floatSource er) x] p
    fmaLanes (fmaRow order + alternatingColumn o) [packed (floatSource er) x] p.precision
    fmaLowest (fmaRow order + fmaColumn o + 1) [scalar (floatScalar er) x] p
    vector .np 0x0F3852 [evexWhen .avx10v2 .w0 (.full 4)] [packed vecSource x]
    vector .np 0x0FC2 [sse [.sse], vexAvx] [packed invalid x, floatPredicate q]
    vector .p66 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] [vecReg left, scalarSource noEr right]
    vector .p66 0x0F7C [sse [.sse3], vexAvx] [packed invalid x]
    vector .p66 0x0F7D [sse [.sse3], vexAvx] [packed invalid x]
    vector .p66 0x0FC2 [sse [.sse2], vexAvx] [packed invalid x, floatPredicate q]
    vector .pF2 0x0F7C [sse [.sse3], vexAvx] [packed invalid x]
    vector .pF2 0x0F7D [sse [.sse3], vexAvx] [packed invalid x]
    vector .pF2 0x0FC2 [sse [.sse2], vexAvx] [scalar invalid x, floatPredicate q]
    vector .pF3 0x0F3852 [evex [.avx512bf16] .w0 (.full 4)] [packed vecSource x]
    vector .pF3 0x0FC2 [sse [.sse], vexAvx] [scalar invalid x, floatPredicate q]
  | .add => 0x58  -- ADDPS ADDPD ADDSS ADDSD VADDPH VADDSH VADDBF16
  | .addsub .double x => vector .p66 0x0FD0 [sse [.sse3], vexAvx] [packed invalid x]  -- ADDSUBPD
  | .addsub .single x => vector .pF2 0x0FD0 [sse [.sse3], vexAvx] [packed invalid x]  -- ADDSUBPS
  | .bfloat16 => bfloat16Op .np (0x0600 + code) x
  | .bfloat16 => bfloat16Op .p66 (0x0500 + code) x
  | .bfloat16 => bfloat16Op .pF2 0x0F3AC2 x  -- VCMPBF16
  | .cmpPacked q .double x =>  -- CMPPD
  | .cmpPacked q .single x =>  -- CMPPS
  | .cmpPackedToMask q p x => cmpPackedToMask [maskOperands (floatSource sae) x, floatPredicate q] p
  | .cmpScalar q .double x =>  -- CMPSD
  | .cmpScalar q .single x =>  -- CMPSS
  | .cmpScalarToMask q p k dst left right =>
  | .comis .signaling .bfloat16 left right =>  -- VCOMISBF16
  | .comis kind p left right => comis [vecReg left, scalarSource sae right] kind p
  | .complexPacked o x => complexPacked [packed (floatSource er) x] o
  | .complexScalar o x => complexScalar [scalar (floatScalar er) x] o
  | .div => 0x5E  -- DIVPS DIVPD DIVSS DIVSD VDIVPH VDIVSH VDIVBF16
  | .dotPairs .bfloat16 x =>  -- VDPBF16PS
  | .dotPairs .half x =>  -- VDPPHPS
  | .double => vector .p66 (0x0F00 + code) [sse [.sse2], vexAvx, evex64] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evex64] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evexScalar64] x
  | .double => vector .p66 0x0F3A41 [sse [.sse41], vexAvx128] x  -- DPPD
  | .double => vector .p66 0x0FC2 [evex64] x  -- VCMPPD
  | .double => vector .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x
  | .double => vector .pF2 0x0FC2 [evexScalar64] x  -- VCMPSD
  | .dpp p x products results => dpp [packed invalid x, imm8 (products ++ results)] p
  | .fmaAlternating o order p x =>
  | .fmadd => 0x8  -- VFMADD231PD and the other VFMADD forms
  | .fmaddsub => 0x6  -- VFMADDSUB231PD and the other VFMADDSUB forms
  | .fmaPacked o order p x => fmaLanes (fmaRow order + fmaColumn o) [packed (floatSource er) x] p
  | .fmaScalar o order p x =>
  | .fmsub => 0xA  -- VFMSUB231PD and the other VFMSUB forms
  | .fmsubadd => 0x7  -- VFMSUBADD231PD and the other VFMSUBADD forms
  | .fnmadd => 0xC  -- VFNMADD231PD and the other VFNMADD forms
  | .fnmsub => 0xE  -- VFNMSUB231PD and the other VFNMSUB forms
  | .half => vector .np (0x0500 + code) [evex16] x
  | .half => vector .np 0x0F3AC2 [evex16] x  -- VCMPPH
  | .half => vector .p66 (0x0600 + code) [evex16] x
  | .half => vector .p66 (0x0600 + code) [evexScalar16] x
  | .half => vector .pF3 (0x0500 + code) [evexScalar16] x
  | .half => vector .pF3 0x0F3AC2 [evexScalar16] x  -- VCMPSH
  | .horizontal .hadd .double x =>  -- HADDPD
  | .horizontal .hadd .single x =>  -- HADDPS
  | .horizontal .hsub .double x =>  -- HSUBPD
  | .horizontal .hsub .single x =>  -- HSUBPS
  | .max => 0x5F  -- MAXPS MAXPD MAXSS MAXSD VMAXPH VMAXSH VMAXBF16
  | .min => 0x5D  -- MINPS MINPD MINSS MINSD VMINPH VMINSH VMINBF16
  | .min | .max => sae
  | .mul => 0x59  -- MULPS MULPD MULSS MULSD VMULPH VMULSH VMULBF16
  | .o132 => 0x90
  | .o213 => 0xA0
  | .o231 => 0xB0
  | .packed o p x => floatLanes (floatCode o) [packed (floatSource (floatRounding o)) x] p
  | .quiet, .double => vector .p66 0x0F2E [sse [.sse2], vexAvx, evexScalar64] x  -- UCOMISD
  | .quiet, .double => vector .pF2 0x0F2E [evexWhen .avx10v2 .w1 (.bytes 8)] x  -- VUCOMXSD
  | .quiet, .half => vector .np 0x052E [evexScalar16] x  -- VUCOMISH
  | .quiet, .half => vector .pF3 0x052E [evexWhen .avx10v2 .w0 (.bytes 2)] x  -- VUCOMXSH
  | .quiet, .single => vector .np 0x0F2E [sse [.sse], vexAvx, evexScalar32] x  -- UCOMISS
  | .quiet, .single => vector .pF3 0x0F2E [evexWhen .avx10v2 .w0 (.bytes 4)] x  -- VUCOMXSS
  | .scalar o p x => floatLowest (floatCode o) [scalar (floatScalar (floatRounding o)) x] p
  | .signaling, .double => vector .p66 0x0F2F [sse [.sse2], vexAvx, evexScalar64] x  -- COMISD
  | .signaling, .double => vector .pF2 0x0F2F [evexWhen .avx10v2 .w1 (.bytes 8)] x  -- VCOMXSD
  | .signaling, .half => vector .np 0x052F [evexScalar16] x  -- VCOMISH
  | .signaling, .half => vector .pF3 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] x  -- VCOMXSH
  | .signaling, .single => vector .np 0x0F2F [sse [.sse], vexAvx, evexScalar32] x  -- COMISS
  | .signaling, .single => vector .pF3 0x0F2F [evexWhen .avx10v2 .w0 (.bytes 4)] x  -- VCOMXSS
  | .single => vector .np (0x0F00 + code) [sse [.sse], vexAvx, evex32] x
  | .single => vector .np 0x0FC2 [evex32] x  -- VCMPPS
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evex32] x
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evexScalar32] x
  | .single => vector .p66 0x0F3A40 [sse [.sse41], vexAvx] x  -- DPPS
  | .single => vector .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x
  | .single => vector .pF3 0x0FC2 [evexScalar32] x  -- VCMPSS
  | .sqrtPacked p x =>  -- SQRTPS SQRTPD VSQRTPH VSQRTBF16
  | .sqrtScalar p x => floatLowest 0x51 [scalar (floatScalar er) x] p  -- SQRTSS SQRTSD VSQRTSH
  | .sub => 0x5C  -- SUBPS SUBPD SUBSS SUBSD VSUBPH VSUBSH VSUBBF16
  | .vcomx kind p left right => vcomx [vecReg left, floatScalar sae right] kind p
  | .vfcmaddc => vector .pF2 0x0656 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFCMADDCPH
  | .vfcmaddc => vector .pF2 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFCMADDCSH
  | .vfcmulc => vector .pF2 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFCMULCPH
  | .vfcmulc => vector .pF2 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFCMULCSH
  | .vfmaddc => vector .pF3 0x0656 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFMADDCPH
  | .vfmaddc => vector .pF3 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFMADDCSH
  | .vfmulc => vector .pF3 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFMULCPH
  | .vfmulc => vector .pF3 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFMULCSH
  | _ => er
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
/-! Forms of floating-point arithmetic and comparison. `code` is the last opcode byte.
/-- VFMADD213PS has row A0 and column 8. The scalar VFMADD213SS is in the next column. -/
@[expose] public section
def alternatingColumn : AlternatingOp → Nat
def cmpPackedToMask (x : List Operands) : Precision → List Form
def cmpScalarToMask (x : List Operands) : IeeePrecision → List Form
def comis (x : List Operands) : CompareKind → Precision → List Form
def complexPacked (x : List Operands) : ComplexOp → List Form
def complexScalar (x : List Operands) : ComplexOp → List Form
def dpp (x : List Operands) : SsePrecision → List Form
def floatCode : FloatOp → Nat
def floatLanes (code : Nat) (x : List Operands) : Precision → List Form
def floatLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
def floatRounding : FloatOp → Rounding → Operands
def fmaColumn : FmaOp → Nat
def fmaLanes (code : Nat) (x : List Operands) : Precision → List Form
def fmaLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
def fmaRow : FmaOrder → Nat
def simdFloatForms : SimdFloat → List Form
def vcomx (x : List Operands) : CompareKind → IeeePrecision → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SimdField
