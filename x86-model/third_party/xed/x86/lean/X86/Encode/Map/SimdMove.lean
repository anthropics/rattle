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

/-! Forms of vector moves.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def wholeVector (legacy : Feature) (w : WBit) : List Encodings :=
  [sse [legacy], vexAvx, evex [] w .fullMem]

/-- A 128-bit instruction whose memory operand has `bytes` bytes. `wide` and `w` are for EVEX
only. -/
def only128 (legacy : Feature) (wide : List Feature) (w : WBit) (bytes : Nat) : List Encodings :=
  [sse [legacy], vexAvx128, evex128 wide w (.bytes bytes)]

def since10v2 (bytes : Nat) : List Encodings :=
  [Decode.needing .avx10v2 (evex128 [] .w0 (.bytes bytes))]

def vecLoad (x : List Operands) : Alignment → Lane → List Form
  | .unaligned, .b8 => vector .pF2 0x0F6F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .b16 => vector .pF2 0x0F6F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b32 => vector .pF3 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b64 => vector .pF3 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .single => vector .np 0x0F10 (wholeVector .sse .w0) x  -- MOVUPS
  | .unaligned, .double => vector .p66 0x0F10 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .aligned, .b32 => vector .p66 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b64 => vector .p66 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .single => vector .np 0x0F28 (wholeVector .sse .w0) x  -- MOVAPS
  | .aligned, .double => vector .p66 0x0F28 (wholeVector .sse2 .w1) x  -- MOVAPD
  | _, _ => []

def vecStore (c : When) (x : List Operands) : Alignment → Lane → List Form
  | .unaligned, .b8 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .b16 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b32 => vectorIf [c] .pF3 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b64 => vectorIf [c] .pF3 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .single => vectorIf [c] .np 0x0F11 (wholeVector .sse .w0) x  -- MOVUPS
  | .unaligned, .double => vectorIf [c] .p66 0x0F11 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .aligned, .b32 => vectorIf [c] .p66 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b64 => vectorIf [c] .p66 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .single => vectorIf [c] .np 0x0F29 (wholeVector .sse .w0) x  -- MOVAPS
  | .aligned, .double => vectorIf [c] .p66 0x0F29 (wholeVector .sse2 .w1) x  -- MOVAPD
  | _, _ => []

def vmovrs (x : List Operands) : Size → List Form
  | .b8 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSB
  | .b16 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSW
  | .b32 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSD
  | .b64 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSQ

def fromInt (x : List Operands) : Size16Up → List Form
  | .b16 => vector .p66 0x056E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b32 => vectorIf [.w .size32] .p66 0x0F6E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b64 => vectorIf [.w .size64] .p66 0x0F6E (only128 .sse2 [] .wig 8) x  -- MOVQ

def toInt (x : List Operands) : Size16Up → List Form
  | .b16 => vector .p66 0x057E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b32 => vectorIf [.w .size32] .p66 0x0F7E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b64 => vectorIf [.w .size64] .p66 0x0F7E (only128 .sse2 [] .wig 8) x  -- MOVQ

def lowestLoad (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 0x056E (since10v2 2) x  -- VMOVW
  | .b32 => vectorIf [c] .pF3 0x0F7E (since10v2 4) x  -- VMOVD
  | .b64 => vectorIf [c] .pF3 0x0F7E (only128 .sse2 [] .w1 8) x  -- MOVQ

def lowestStore (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 0x057E (since10v2 2) x  -- VMOVW
  | .b32 => vectorIf [c] .p66 0x0FD6 (since10v2 4) x  -- VMOVD
  | .b64 => vectorIf [c] .p66 0x0FD6 (only128 .sse2 [] .w1 8) x  -- MOVQ

/-- Loads have the last opcode byte 10 and stores 11. -/
def scalarMove (code : Nat) (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 (0x0500 + code) [evexScalar16] x  -- VMOVSH
  | .b32 => vectorIf [c] .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x  -- MOVSS
  | .b64 => vectorIf [c] .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x  -- MOVSD

def pextr (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A14 (only128 .sse41 [.avx512bw] .wig 1) x  -- PEXTRB
  | .b16 => vector .p66 0x0F3A15 (only128 .sse41 [.avx512bw] .wig 2) x  -- PEXTRW
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 4) x  -- PEXTRD
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 8) x  -- PEXTRQ

def pinsr (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A20 (only128 .sse41 [.avx512bw] .wig 1) x  -- PINSRB
  | .b16 => vector .p66 0x0FC4 (only128 .sse2 [.avx512bw] .wig 2) x  -- PINSRW
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 4) x  -- PINSRD
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 8) x  -- PINSRQ

def widen (x : List Operands) : Sign → Widths → List Form
  | .unsigned, .bw =>  -- PMOVZXBW
    vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] x
  | .unsigned, .bd => vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXBD
  | .unsigned, .bq => vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVZXBQ
  | .unsigned, .wd => vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVZXWD
  | .unsigned, .wq => vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXWQ
  | .unsigned, .dq => vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVZXDQ
  | .signed, .bw => vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] x  -- PMOVSXBW
  | .signed, .bd => vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXBD
  | .signed, .bq => vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVSXBQ
  | .signed, .wd => vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVSXWD
  | .signed, .wq => vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXWQ
  | .signed, .dq => vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVSXDQ

def narrow (x : List Operands) : Narrowing → Widths → List Form
  | .truncate, .bw => vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVWB
  | .truncate, .bd => vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] x  -- VPMOVDB
  | .truncate, .bq => vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] x  -- VPMOVQB
  | .truncate, .wd => vector .pF3 0x0F3833 [evex [] .w0 .halfMem] x  -- VPMOVDW
  | .truncate, .wq => vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] x  -- VPMOVQW
  | .truncate, .dq => vector .pF3 0x0F3835 [evex [] .w0 .halfMem] x  -- VPMOVQD
  | .saturate .unsigned, .bw => vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVUSWB
  | .saturate .unsigned, .bd => vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] x  -- VPMOVUSDB
  | .saturate .unsigned, .bq => vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] x  -- VPMOVUSQB
  | .saturate .unsigned, .wd => vector .pF3 0x0F3813 [evex [] .w0 .halfMem] x  -- VPMOVUSDW
  | .saturate .unsigned, .wq => vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] x  -- VPMOVUSQW
  | .saturate .unsigned, .dq => vector .pF3 0x0F3815 [evex [] .w0 .halfMem] x  -- VPMOVUSQD
  | .saturate .signed, .bw => vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVSWB
  | .saturate .signed, .bd => vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] x  -- VPMOVSDB
  | .saturate .signed, .bq => vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] x  -- VPMOVSQB
  | .saturate .signed, .wd => vector .pF3 0x0F3823 [evex [] .w0 .halfMem] x  -- VPMOVSDW
  | .saturate .signed, .wq => vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] x  -- VPMOVSQW
  | .saturate .signed, .dq => vector .pF3 0x0F3825 [evex [] .w0 .halfMem] x  -- VPMOVSQD

def vmaskmovLoad (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F388C [vex [.avx2] .w0] x  -- VPMASKMOVD
  | .b64 => vector .p66 0x0F388C [vex [.avx2] .w1] x  -- VPMASKMOVQ
  | .single => vector .p66 0x0F382C [vex [.avx] .w0] x  -- VMASKMOVPS
  | .double => vector .p66 0x0F382D [vex [.avx] .w0] x  -- VMASKMOVPD

def vmaskmovStore (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F388E [vex [.avx2] .w0] x  -- VPMASKMOVD
