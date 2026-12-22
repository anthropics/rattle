





      [opSize32or64 sz, mem dst]
    op 0x0FAE [.mandatory .np, .memory, .digit 0, .has .fxsave] [opSize32or64 sz, mem dst]
    op 0x0FAE [.mandatory .np, .memory, .digit 1, .has .fxsave] [opSize32or64 sz, mem src]
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsave] [opSize32or64 sz, mem dst]
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsave] [opSize32or64 sz, mem src]
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 6, .has .xsaveopt]
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 3, .has .xsaves] [opSize32or64 sz, mem src]
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsavec] [opSize32or64 sz, mem dst]
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsaves] [opSize32or64 sz, mem dst]
  | .emms => vector .np 0x0F77 [mmx [.mmx]] []
  | .fxrstor sz src =>
  | .fxsave sz dst =>
  | .ldmxcsr src => vectorIf [.memory, .digit 2] .np 0x0FAE [sse [.sse]] [mem src]
  | .stmxcsr dst => vectorIf [.memory, .digit 3] .np 0x0FAE [sse [.sse]] [mem dst]
  | .vldmxcsr src => vectorIf [.memory, .digit 2] .np 0x0FAE [vexAvx128] [mem src]
  | .vstmxcsr dst => vectorIf [.memory, .digit 3] .np 0x0FAE [vexAvx128] [mem dst]
  | .vzeroall => vector .np 0x0F77 [vex256 [.avx] .wig] []
  | .vzeroupper => vector .np 0x0F77 [vexAvx128] []
  | .xgetbv => op 0x0F01 [.mandatory .np, .modrm 0xD0, .has .xsave] []
  | .xrstor .xrstor sz src =>
  | .xrstor .xrstors sz src =>
  | .xsave .xsave sz dst =>
  | .xsave .xsavec sz dst =>
  | .xsave .xsaveopt sz dst =>
  | .xsave .xsaves sz dst =>
  | .xsetbv => op 0x0F01 [.mandatory .np, .modrm 0xD1, .has .xsave] []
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
/-! Forms of the instructions that manage x87 and vector state.
@[expose] public section
def stateForms : StateInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
