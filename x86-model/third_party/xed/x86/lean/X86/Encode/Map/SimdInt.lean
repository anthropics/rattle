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

/-! Forms of integer arithmetic and logic on lanes.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def packedBinary (x : List Operands) : PackedOp → Size → List Form
  | .padd, .b8 => vector .p66 0x0FFC [sinceMmx, evexBw] x  -- PADDB
  | .padd, .b16 => vector .p66 0x0FFD [sinceMmx, evexBw] x  -- PADDW
  | .padd, .b32 => vector .p66 0x0FFE [sinceMmx, evex32] x  -- PADDD
  | .padd, .b64 => vector .p66 0x0FD4 [sinceSse2, evex64] x  -- PADDQ
  | .psub, .b8 => vector .p66 0x0FF8 [sinceMmx, evexBw] x  -- PSUBB
  | .psub, .b16 => vector .p66 0x0FF9 [sinceMmx, evexBw] x  -- PSUBW
  | .psub, .b32 => vector .p66 0x0FFA [sinceMmx, evex32] x  -- PSUBD
  | .psub, .b64 => vector .p66 0x0FFB [sinceSse2, evex64] x  -- PSUBQ
  | .pand, .b32 => vector .p66 0x0FDB [evex32] x  -- VPANDD
  | .pand, .b64 => vector .p66 0x0FDB [sinceMmx, evex64] x  -- PAND VPANDQ
  | .pandn, .b32 => vector .p66 0x0FDF [evex32] x  -- VPANDND
  | .pandn, .b64 => vector .p66 0x0FDF [sinceMmx, evex64] x  -- PANDN VPANDNQ
  | .por, .b32 => vector .p66 0x0FEB [evex32] x  -- VPORD
  | .por, .b64 => vector .p66 0x0FEB [sinceMmx, evex64] x  -- POR VPORQ
  | .pxor, .b32 => vector .p66 0x0FEF [evex32] x  -- VPXORD
  | .pxor, .b64 => vector .p66 0x0FEF [sinceMmx, evex64] x  -- PXOR VPXORQ
  | .pmull, .b16 => vector .p66 0x0FD5 [sinceMmx, evexBw] x  -- PMULLW
  | .pmull, .b32 => vector .p66 0x0F3840 [sinceSse41, evex32] x  -- PMULLD
  | .pmull, .b64 => vector .p66 0x0F3840 [evex [.avx512dq] .w1 (.full 8)] x  -- VPMULLQ
  | .pavg, .b8 => vector .p66 0x0FE0 [sinceSse1, evexBw] x  -- PAVGB
  | .pavg, .b16 => vector .p66 0x0FE3 [sinceSse1, evexBw] x  -- PAVGW
  | .padds .unsigned, .b8 => vector .p66 0x0FDC [sinceMmx, evexBw] x  -- PADDUSB
  | .padds .unsigned, .b16 => vector .p66 0x0FDD [sinceMmx, evexBw] x  -- PADDUSW
  | .padds .signed, .b8 => vector .p66 0x0FEC [sinceMmx, evexBw] x  -- PADDSB
  | .padds .signed, .b16 => vector .p66 0x0FED [sinceMmx, evexBw] x  -- PADDSW
  | .psubs .unsigned, .b8 => vector .p66 0x0FD8 [sinceMmx, evexBw] x  -- PSUBUSB
  | .psubs .unsigned, .b16 => vector .p66 0x0FD9 [sinceMmx, evexBw] x  -- PSUBUSW
  | .psubs .signed, .b8 => vector .p66 0x0FE8 [sinceMmx, evexBw] x  -- PSUBSB
  | .psubs .signed, .b16 => vector .p66 0x0FE9 [sinceMmx, evexBw] x  -- PSUBSW
  | .pmin .unsigned, .b8 => vector .p66 0x0FDA [sinceSse1, evexBw] x  -- PMINUB
  | .pmin .unsigned, .b16 => vector .p66 0x0F383A [sinceSse41, evexBw] x  -- PMINUW
  | .pmin .unsigned, .b32 => vector .p66 0x0F383B [sinceSse41, evex32] x  -- PMINUD
  | .pmin .unsigned, .b64 => vector .p66 0x0F383B [evex64] x  -- VPMINUQ
  | .pmin .signed, .b8 => vector .p66 0x0F3838 [sinceSse41, evexBw] x  -- PMINSB
  | .pmin .signed, .b16 => vector .p66 0x0FEA [sinceSse1, evexBw] x  -- PMINSW
  | .pmin .signed, .b32 => vector .p66 0x0F3839 [sinceSse41, evex32] x  -- PMINSD
  | .pmin .signed, .b64 => vector .p66 0x0F3839 [evex64] x  -- VPMINSQ
  | .pmax .unsigned, .b8 => vector .p66 0x0FDE [sinceSse1, evexBw] x  -- PMAXUB
  | .pmax .unsigned, .b16 => vector .p66 0x0F383E [sinceSse41, evexBw] x  -- PMAXUW
  | .pmax .unsigned, .b32 => vector .p66 0x0F383F [sinceSse41, evex32] x  -- PMAXUD
  | .pmax .unsigned, .b64 => vector .p66 0x0F383F [evex64] x  -- VPMAXUQ
  | .pmax .signed, .b8 => vector .p66 0x0F383C [sinceSse41, evexBw] x  -- PMAXSB
  | .pmax .signed, .b16 => vector .p66 0x0FEE [sinceSse1, evexBw] x  -- PMAXSW
  | .pmax .signed, .b32 => vector .p66 0x0F383D [sinceSse41, evex32] x  -- PMAXSD
  | .pmax .signed, .b64 => vector .p66 0x0F383D [evex64] x  -- VPMAXSQ
  | .pmulh .unsigned, .b16 => vector .p66 0x0FE4 [sinceSse1, evexBw] x  -- PMULHUW
  | .pmulh .signed, .b16 => vector .p66 0x0FE5 [sinceMmx, evexBw] x  -- PMULHW
  | .pmulhrs, .b16 => vector .p66 0x0F380B [sinceSsse3, evexBw] x  -- PMULHRSW
  | .pmuldq .unsigned, .b64 => vector .p66 0x0FF4 [sinceSse2, evex64] x  -- PMULUDQ
  | .pmuldq .signed, .b64 => vector .p66 0x0F3828 [sinceSse41, evex64] x
  | .psign, .b8 => vector .p66 0x0F3808 [sinceSsse3] x  -- PSIGNB
  | .psign, .b16 => vector .p66 0x0F3809 [sinceSsse3] x  -- PSIGNW
  | .psign, .b32 => vector .p66 0x0F380A [sinceSsse3] x  -- PSIGND
  | .shiftv .shl, .b16 => vector .p66 0x0F3812 [evex [.avx512bw] .w1 .fullMem] x  -- VPSLLVW
  | .shiftv .shl, .b32 => vector .p66 0x0F3847 [vex [.avx2] .w0, evex32] x  -- VPSLLVD
  | .shiftv .shl, .b64 => vector .p66 0x0F3847 [vex [.avx2] .w1, evex64] x  -- VPSLLVQ
  | .shiftv .shr, .b16 => vector .p66 0x0F3810 [evex [.avx512bw] .w1 .fullMem] x  -- VPSRLVW
  | .shiftv .shr, .b32 => vector .p66 0x0F3845 [vex [.avx2] .w0, evex32] x  -- VPSRLVD
  | .shiftv .shr, .b64 => vector .p66 0x0F3845 [vex [.avx2] .w1, evex64] x  -- VPSRLVQ
  | .shiftv .sar, .b16 => vector .p66 0x0F3811 [evex [.avx512bw] .w1 .fullMem] x  -- VPSRAVW
  | .shiftv .sar, .b32 => vector .p66 0x0F3846 [vex [.avx2] .w0, evex32] x  -- VPSRAVD
  | .shiftv .sar, .b64 => vector .p66 0x0F3846 [evex64] x  -- VPSRAVQ
  | .shiftv .rol, .b32 => vector .p66 0x0F3815 [evex32] x  -- VPROLVD
  | .shiftv .rol, .b64 => vector .p66 0x0F3815 [evex64] x  -- VPROLVQ
  | .shiftv .ror, .b32 => vector .p66 0x0F3814 [evex32] x  -- VPRORVD
  | .shiftv .ror, .b64 => vector .p66 0x0F3814 [evex64] x  -- VPRORVQ
  | _, _ => []

def logicCode : LogicOp → Nat
  | .and => 0x0F54  -- ANDPS ANDPD
  | .andn => 0x0F55  -- ANDNPS ANDNPD
  | .or => 0x0F56  -- ORPS ORPD
  | .xor => 0x0F57  -- XORPS XORPD

def packedUnary (x : List Operands) : PackedUnaryOp → Size → List Form
  | .pabs, .b8 => vector .p66 0x0F381C [sinceSsse3, evexBw] x  -- PABSB
  | .pabs, .b16 => vector .p66 0x0F381D [sinceSsse3, evexBw] x  -- PABSW
  | .pabs, .b32 => vector .p66 0x0F381E [sinceSsse3, evex32] x  -- PABSD
  | .pabs, .b64 => vector .p66 0x0F381F [evex64] x  -- VPABSQ
  | .vplzcnt, .b32 => vector .p66 0x0F3844 [evex [.avx512cd] .w0 (.full 4)] x  -- VPLZCNTD
  | .vplzcnt, .b64 => vector .p66 0x0F3844 [evex [.avx512cd] .w1 (.full 8)] x  -- VPLZCNTQ
  | .vpopcnt, .b8 => vector .p66 0x0F3854 [evex [.avx512bitalg] .w0 .fullMem] x  -- VPOPCNTB
  | .vpopcnt, .b16 => vector .p66 0x0F3854 [evex [.avx512bitalg] .w1 .fullMem] x  -- VPOPCNTW
  | .vpopcnt, .b32 => vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w0 (.full 4)] x  -- VPOPCNTD
  | .vpopcnt, .b64 => vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w1 (.full 8)] x  -- VPOPCNTQ
