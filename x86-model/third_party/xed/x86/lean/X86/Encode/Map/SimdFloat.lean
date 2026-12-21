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

/-! Forms of floating-point arithmetic and comparison. `code` is the last opcode byte.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def floatCode : FloatOp → Nat
  | .add => 0x58  -- ADDPS ADDPD ADDSS ADDSD VADDPH VADDSH VADDBF16
  | .sub => 0x5C  -- SUBPS SUBPD SUBSS SUBSD VSUBPH VSUBSH VSUBBF16
  | .mul => 0x59  -- MULPS MULPD MULSS MULSD VMULPH VMULSH VMULBF16
  | .div => 0x5E  -- DIVPS DIVPD DIVSS DIVSD VDIVPH VDIVSH VDIVBF16
  | .min => 0x5D  -- MINPS MINPD MINSS MINSD VMINPH VMINSH VMINBF16
  | .max => 0x5F  -- MAXPS MAXPD MAXSS MAXSD VMAXPH VMAXSH VMAXBF16

def floatRounding : FloatOp → Rounding → Operands
  | .min | .max => sae
  | _ => er

def floatLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
  | .half => vector .pF3 (0x0500 + code) [evexScalar16] x
  | .single => vector .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x
  | .double => vector .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x

def floatLanes (code : Nat) (x : List Operands) : Precision → List Form
  | .half => vector .np (0x0500 + code) [evex16] x
  | .single => vector .np (0x0F00 + code) [sse [.sse], vexAvx, evex32] x
  | .double => vector .p66 (0x0F00 + code) [sse [.sse2], vexAvx, evex64] x
  | .bfloat16 => bfloat16Op .p66 (0x0500 + code) x

/-- VFMADD213PS has row A0 and column 8. The scalar VFMADD213SS is in the next column. -/
def fmaRow : FmaOrder → Nat
  | .o132 => 0x90
  | .o213 => 0xA0
  | .o231 => 0xB0

def fmaColumn : FmaOp → Nat
  | .fmadd => 0x8  -- VFMADD231PD and the other VFMADD forms
  | .fmsub => 0xA  -- VFMSUB231PD and the other VFMSUB forms
  | .fnmadd => 0xC  -- VFNMADD231PD and the other VFNMADD forms
  | .fnmsub => 0xE  -- VFNMSUB231PD and the other VFNMSUB forms

def alternatingColumn : AlternatingOp → Nat
  | .fmaddsub => 0x6  -- VFMADDSUB231PD and the other VFMADDSUB forms
  | .fmsubadd => 0x7  -- VFMSUBADD231PD and the other VFMSUBADD forms

def fmaLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 (0x0600 + code) [evexScalar16] x
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evexScalar32] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evexScalar64] x

def fmaLanes (code : Nat) (x : List Operands) : Precision → List Form
  | .half => vector .p66 (0x0600 + code) [evex16] x
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evex32] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evex64] x
  | .bfloat16 => bfloat16Op .np (0x0600 + code) x

def dpp (x : List Operands) : SsePrecision → List Form
  | .single => vector .p66 0x0F3A40 [sse [.sse41], vexAvx] x  -- DPPS
  | .double => vector .p66 0x0F3A41 [sse [.sse41], vexAvx128] x  -- DPPD

