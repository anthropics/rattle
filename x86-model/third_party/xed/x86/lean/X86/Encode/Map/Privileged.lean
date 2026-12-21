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

public import X86.Encode.SystemField

/-! Forms of instructions that run only at privilege level 0.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def privilegedForms : Privileged → List Form
  | .sysret sz =>
    op 0x0F07 [.only64] [opSize32or64 sz] ++ onlyIf (sz == .b32) (op 0x0F07 [.amd, .not64] [])
  | .sysexit sz => op 0x0F35 [.has .sep] [opSize32or64 sz]
  | .erets => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred] []
  | .eretu => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred] []
  | .swapgs => op 0x0F01 [.only64, .modrm 0xF8] []
  | .clac => op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] []
  | .stac => op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] []
