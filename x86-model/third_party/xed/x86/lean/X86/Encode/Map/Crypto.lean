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

/-! Forms of cryptographic instructions.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- `narrow` is the feature for 128 bits, and `wide` for 256-bit VEX and for EVEX. -/
def blockwise (narrow wide : Feature) : List Encodings :=
  [sse [narrow], vex128 [narrow, .avx] .wig, vex256 [wide] .wig, evex [wide] .wig .fullMem]

def galois (w : WBit) (t : TupleType) : List Encodings :=
  [sse [.gfni], vex [.gfni, .avx] w, evex [.gfni] w t]

def cryptoForms : Crypto → List Form
  | .aes .aesenc x => vector .p66 0x0F38DC (blockwise .aes .vaes) [unmasked x]
  | .aes .aesenclast x => vector .p66 0x0F38DD (blockwise .aes .vaes) [unmasked x]
  | .aes .aesdec x => vector .p66 0x0F38DE (blockwise .aes .vaes) [unmasked x]
  | .aes .aesdeclast x => vector .p66 0x0F38DF (blockwise .aes .vaes) [unmasked x]
