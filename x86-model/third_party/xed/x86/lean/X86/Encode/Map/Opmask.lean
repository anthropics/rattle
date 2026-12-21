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

/-! Forms of instructions on mask registers.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The prefix and W give the size. `word` is the feature of the 16-bit form. -/
def maskSizes (code : Nat) (e : List Feature → WBit → Encodings) (word : Feature)
    (x : List Operands) : Size → List Form
  | .b8 => vector .p66 code [e [.avx512dq] .w0] x
  | .b16 => vector .np code [e [word] .w0] x
  | .b32 => vector .p66 code [e [.avx512bw] .w1] x
  | .b64 => vector .np code [e [.avx512bw] .w1] x

def maskGprSizes (code : Nat) (x : List Operands) : Size → List Form
  | .b8 => vector .p66 code [vexOrApx [.avx512dq] .w0] x
  | .b16 => vector .np code [vexOrApx [.avx512f] .w0] x
  | .b32 => vector .pF2 code [vexOrApx [.avx512bw] .size32] x
  | .b64 => vector .pF2 code [vexOrApx [.avx512bw] .size64] x

/-- KMOVB, KMOVW, KMOVD and KMOVQ. -/
def kmov : MaskMove → Size → List Form
  | .copy dst src => maskSizes 0x0F90 vexOrApx .avx512f [maskReg dst, maskRm src]
  | .fromMem dst src => maskSizes 0x0F90 vexOrApx .avx512f [maskReg dst, mem src]
  | .toMem dst src => maskSizes 0x0F91 vexOrApx .avx512f [mem dst, maskReg src]
  | .fromGpr dst src => maskGprSizes 0x0F92 [maskReg dst, rmGpr src]
  | .toGpr dst src => maskGprSizes 0x0F93 [regGpr dst, maskRm src]

