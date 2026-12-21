






    op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .hle] []
    rtmOp 0x0F01 [.mandatory .np, .modrm 0xD6] [] ++
    rtmOp 0xC7 [.modrm 0xF8] [opSize .b16, signedFor .b16 offset] ++
    rtmOp 0xC7 [.modrm 0xF8] [opSize .b32, signedFor .b32 offset]
  op code (conditions ++ [.has .rtm]) x
  | .xabort reason => rtmOp 0xC6 [.modrm 0xF8] [imm8 reason]
  | .xbegin offset =>
  | .xend => rtmOp 0x0F01 [.mandatory .np, .modrm 0xD5] []
  | .xresldtrk => op 0x0F01 [.mandatory .pF2, .modrm 0xE9, .has .tsxLdtrk] []
  | .xsusldtrk => op 0x0F01 [.mandatory .pF2, .modrm 0xE8, .has .tsxLdtrk] []
  | .xtest =>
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
/-! Forms of transactions.
@[expose] public section
def rtmOp (code : Nat) (conditions : List When) (x : List Operands) : List Form :=
def tsxForms : TsxInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
