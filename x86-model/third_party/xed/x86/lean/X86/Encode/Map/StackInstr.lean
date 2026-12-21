





      [registerPair first second, require (first != second)]
    map4 0x048F [.mandatory .np, .register, .digit 0]
    map4 0x04FF [.mandatory .np, .register, .digit 6] [registerPair first second]
    op 0x50 [] [stackOpSize sz, opcodeReg src] ++
    op 0x58 [] [stackOpSize sz, opcodeReg dst] ++ op 0x8F [.digit 0] [stackOpSize sz, rm (.reg dst)]
    op 0x68 [] [stackOpSize sz, imm sz.size src]
    op 0x6A [] [stackOpSize sz, signedImm8 sz.size src] ++
    op 0xFF [.digit 6] [stackOpSize sz, rmSource (.reg src)]
  | .enter sz frameSize level => op 0xC8 [] [stackOpSize sz, unsigned frameSize, imm8 level]
  | .leave sz => op 0xC9 [] [stackOpSize sz]
  | .pop sz (.reg dst) =>
  | .pop sz dst => op 0x8F [.digit 0] [stackOpSize sz, rm dst]
  | .pop2 first second =>
  | .popa sz => op 0x61 [.not64] [opSize16or32 sz]
  | .push sz (.imm src) =>
  | .push sz (.reg src) =>
  | .push sz src => op 0xFF [.digit 6] [stackOpSize sz, rmSource src]
  | .push2 first second =>
  | .pusha sz => op 0x60 [.not64] [opSize16or32 sz]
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
/-! Forms of pushes, pops and stack frames.
@[expose] public section
def stackForms : StackInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
