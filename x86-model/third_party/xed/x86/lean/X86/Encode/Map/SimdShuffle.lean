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

/-! Forms of instructions that rearrange lanes.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def punpck (x : List Operands) : Half → Lane → List Form
  | .low, .b8 => vector .p66 0x0F60 [sinceMmx, evexBw] x  -- PUNPCKLBW
  | .low, .b16 => vector .p66 0x0F61 [sinceMmx, evexBw] x  -- PUNPCKLWD
  | .low, .b32 => vector .p66 0x0F62 [sinceMmx, evex32] x  -- PUNPCKLDQ
  | .low, .b64 => vector .p66 0x0F6C [sse [.sse2], vexInt .wig, evex64] x  -- PUNPCKLQDQ
  | .high, .b8 => vector .p66 0x0F68 [sinceMmx, evexBw] x  -- PUNPCKHBW
  | .high, .b16 => vector .p66 0x0F69 [sinceMmx, evexBw] x  -- PUNPCKHWD
  | .high, .b32 => vector .p66 0x0F6A [sinceMmx, evex32] x  -- PUNPCKHDQ
  | .high, .b64 => vector .p66 0x0F6D [sse [.sse2], vexInt .wig, evex64] x  -- PUNPCKHQDQ
  | _, _ => []

def unpck (x : List Operands) : Half → Lane → List Form
  | .low, .single => vector .np 0x0F14 [sse [.sse], vexAvx, evex32] x  -- UNPCKLPS
  | .low, .double => vector .p66 0x0F14 [sse [.sse2], vexAvx, evex64] x  -- UNPCKLPD
  | .high, .single => vector .np 0x0F15 [sse [.sse], vexAvx, evex32] x  -- UNPCKHPS
  | .high, .double => vector .p66 0x0F15 [sse [.sse2], vexAvx, evex64] x  -- UNPCKHPD
  | _, _ => []

def blendv (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3810 [sse [.sse41]] x  -- PBLENDVB
  | .b32 => vector .p66 0x0F3814 [sse [.sse41]] x  -- BLENDVPS
  | .b64 => vector .p66 0x0F3815 [sse [.sse41]] x  -- BLENDVPD
  | _ => []

def vblendv (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A4C [vexInt .w0] x  -- VPBLENDVB
  | .b32 => vector .p66 0x0F3A4A [vex [.avx] .w0] x  -- VBLENDVPS
  | .b64 => vector .p66 0x0F3A4B [vex [.avx] .w0] x  -- VBLENDVPD
  | _ => []

def pack (x : List Operands) : Sign → PackSize → List Form
  | .unsigned, .wb => vector .p66 0x0F67 [sinceMmx, evexBw] x  -- PACKUSWB
  | .unsigned, .dw =>  -- PACKUSDW
    vector .p66 0x0F382B [sinceSse41, evex [.avx512bw] .w0 (.full 4)] x
  | .signed, .wb => vector .p66 0x0F63 [sinceMmx, evexBw] x  -- PACKSSWB
  | .signed, .dw => vector .p66 0x0F6B [sinceMmx, evex [.avx512bw] .w0 (.full 4)] x  -- PACKSSDW

def shuffle (x : List Operands) : ShuffleOp → List Form
  | .pshuflw => vector .pF2 0x0F70 [sinceSse1, evexBw] x  -- PSHUFW PSHUFLW
  | .pshufhw => vector .pF3 0x0F70 [sse [.sse2], vexInt .wig, evexBw] x  -- PSHUFHW
  | .pshufd => vector .p66 0x0F70 [sse [.sse2], vexInt .wig, evex32] x  -- PSHUFD
  | .vpermilps => vector .p66 0x0F3A04 [vex [.avx] .w0, evex32] x  -- VPERMILPS
  | .vpermilpd => vector .p66 0x0F3A05 [vex [.avx] .w0, evex64] x  -- VPERMILPD
  | .vpermq => vector .p66 0x0F3A00 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] x  -- VPERMQ
  | .vpermpd => vector .p66 0x0F3A01 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] x  -- VPERMPD

def vshuf (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F3A43 [evex256Up [] .w0 (.full 4)] x  -- VSHUFI32X4
  | .b64 => vector .p66 0x0F3A43 [evex256Up [] .w1 (.full 8)] x  -- VSHUFI64X2
  | .single => vector .p66 0x0F3A23 [evex256Up [] .w0 (.full 4)] x  -- VSHUFF32X4
  | .double => vector .p66 0x0F3A23 [evex256Up [] .w1 (.full 8)] x  -- VSHUFF64X2

def vperm (x : List Operands) : VpermOp → Lane → List Form
  | .vperm, .b8 => vector .p66 0x0F388D [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMB
  | .vperm, .b16 => vector .p66 0x0F388D [evex [.avx512bw] .w1 .fullMem] x  -- VPERMW
  | .vperm, .b32 =>  -- VPERMD
    vector .p66 0x0F3836 [evex256Up [] .w0 (.full 4)] x ++
    vector .p66 0x0F3836 [vex256 [.avx2] .w0] x
  | .vperm, .b64 => vector .p66 0x0F3836 [evex256Up [] .w1 (.full 8)] x  -- VPERMQ
  | .vperm, .single =>  -- VPERMPS
    vector .p66 0x0F3816 [evex256Up [] .w0 (.full 4)] x ++
    vector .p66 0x0F3816 [vex256 [.avx2] .w0] x
  | .vperm, .double => vector .p66 0x0F3816 [evex256Up [] .w1 (.full 8)] x  -- VPERMPD
  | .vpermi2, .b8 => vector .p66 0x0F3875 [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMI2B
  | .vpermi2, .b16 => vector .p66 0x0F3875 [evex [.avx512bw] .w1 .fullMem] x  -- VPERMI2W
  | .vpermi2, .b32 => vector .p66 0x0F3876 [evex32] x  -- VPERMI2D
  | .vpermi2, .b64 => vector .p66 0x0F3876 [evex64] x  -- VPERMI2Q
  | .vpermi2, .single => vector .p66 0x0F3877 [evex32] x  -- VPERMI2PS
  | .vpermi2, .double => vector .p66 0x0F3877 [evex64] x  -- VPERMI2PD
  | .vpermt2, .b8 => vector .p66 0x0F387D [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMT2B
  | .vpermt2, .b16 => vector .p66 0x0F387D [evex [.avx512bw] .w1 .fullMem] x  -- VPERMT2W
  | .vpermt2, .b32 => vector .p66 0x0F387E [evex32] x  -- VPERMT2D
  | .vpermt2, .b64 => vector .p66 0x0F387E [evex64] x  -- VPERMT2Q
  | .vpermt2, .single => vector .p66 0x0F387F [evex32] x  -- VPERMT2PS
  | .vpermt2, .double => vector .p66 0x0F387F [evex64] x  -- VPERMT2PD

def blend (x : List Operands) : Lane → List Form
  | .b16 => vector .p66 0x0F3A0E [sinceSse41] x  -- PBLENDW
  | .b32 => vector .p66 0x0F3A02 [vex [.avx2] .w0] x  -- VPBLENDD
  | .single => vector .p66 0x0F3A0C [sse [.sse41], vexAvx] x  -- BLENDPS
  | .double => vector .p66 0x0F3A0D [sse [.sse41], vexAvx] x  -- BLENDPD
  | _ => []

def vblendm (x : List Operands) : Lane → List Form
