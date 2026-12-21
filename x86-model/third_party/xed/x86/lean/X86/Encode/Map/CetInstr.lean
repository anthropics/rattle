





      [opSize32or64 sz, mem dst, regGpr src]
      [opSize32or64 sz, mem dst, regGpr src]
    op 0x0FAE [.mandatory .pF3, .register, .digit 5, .has .cetSs] [opSize32or64 sz, rmGpr count]
    withApx 0x0F38F5 0x0465 [.mandatory .p66, .memory, .has .cetSs]
    withApx 0x0F38F6 0x0466 [.mandatory .np, .memory, .has .cetSs]
  | .clrssbsy token => op 0x0FAE [.mandatory .pF3, .memory, .digit 6, .has .cetSs] [mem token]
  | .endbr32 => op 0x0F1E [.mandatory .pF3, .modrm 0xFB] []
  | .endbr64 => op 0x0F1E [.mandatory .pF3, .modrm 0xFA] []
  | .incssp sz count =>
  | .rdssp sz dst => op 0x0F1E [.mandatory .pF3, .register, .digit 1] [opSize32or64 sz, rmGpr dst]
  | .rstorssp token => op 0x0F01 [.mandatory .pF3, .memory, .digit 5, .has .cetSs] [mem token]
  | .saveprevssp => op 0x0F01 [.mandatory .pF3, .modrm 0xEA, .has .cetSs] []
  | .setssbsy => op 0x0F01 [.mandatory .pF3, .modrm 0xE8, .has .cetSs] []
  | .wrss sz dst src =>
  | .wruss sz dst src =>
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
/-! Forms of control-flow enforcement.
@[expose] public section
def cetForms : CetInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
