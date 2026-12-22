





      [dataSeg s, addressSize asz, rmGpr address]
    op 0x0F01 [.mandatory .np, .modrm 0xC8, .has .monitor] [dataSeg s, addressSize asz]
    op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .monitor] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .mwait] []
    op 0x0F01 [.mandatory .np, .modrm 0xFA, .has .monitorx] [dataSeg s, addressSize asz]
    op 0x0FAE [.mandatory .p66, .register, .digit 6, .has .waitpkg] [rmGpr control]
    op 0x0FAE [.mandatory .pF2, .register, .digit 6, .has .waitpkg] [rmGpr control]
    op 0x0FAE [.mandatory .pF3, .register, .digit 6, .has .waitpkg]
  | .monitor s asz =>
  | .monitorx s asz =>
  | .mwait =>
  | .mwaitx => op 0x0F01 [.mandatory .np, .modrm 0xFB, .has .monitorx] []
  | .tpause control =>
  | .umonitor s asz address =>
  | .umwait control =>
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
/-! Forms of waiting.
@[expose] public section
def waitForms : WaitInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
