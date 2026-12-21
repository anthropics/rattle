






      [rmGpr r, narrowed 32 index]
    map4 0x04F8 [.only64, .mandatory p, .w .w0, .register, .has .userMsr] [rmGpr r, regSource index]
    op 0x0F38F8 [.only64, .mandatory p, .register, .has .userMsr] [rmGpr r, regSource index] ++
    op 0x0FAE [.mandatory .pF3, .digit 4, .has .ptwrite] [opSize32or64 sz, rm src]
    op 0x0FC7 [.noRep, .register, .digit 6, .has .rdrand] [opSize sz, rmGpr dst]
    op 0x0FC7 [.noRep, .register, .digit 7, .has .rdseed] [opSize sz, rmGpr dst]
    vectorIf [.register, .digit 0, .only64] p 0x07F8 [vexOrApx [.userMsr] .w0]
  | .cpuid => op 0x0FA2 [] []
  | .imm index =>
  | .ptwrite sz src =>
  | .random .rdrand sz dst =>
  | .random .rdseed sz dst =>
  | .rdpid dst => op 0x0FC7 [.mandatory .pF3, .register, .digit 7, .has .rdpid] [rmGpr dst]
  | .rdpkru => op 0x0F01 [.mandatory .np, .modrm 0xEE, .has .pku] []
  | .rdpmc => op 0x0F33 [] []
  | .rdpru => op 0x0F01 [.noRep, .modrm 0xFD, .has .rdpru] []
  | .rdtsc => op 0x0F31 [] []
  | .rdtscp => op 0x0F01 [.modrm 0xF9, .has .rdtscp] []
  | .rsm => op 0x0FAA [] []
  | .sgdt sz dst => op 0x0F01 [.memory, .digit 0] [tableOpSize sz, mem dst]
  | .sidt sz dst => op 0x0F01 [.memory, .digit 1] [tableOpSize sz, mem dst]
  | .sldt dst => op 0x0F00 [.digit 0] [regMem16 dst]
  | .smsw dst => op 0x0F01 [.digit 4] [regMem16 dst]
  | .str dst => op 0x0F00 [.digit 1] [regMem16 dst]
  | .urdmsr dst index => userMsr .pF2 dst index
  | .uwrmsr index src => userMsr .pF3 src index
  | .wrpkru => op 0x0F01 [.mandatory .np, .modrm 0xEF, .has .pku] []
  | index =>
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
/-! Forms of system instructions that user code may be allowed to run, and RSM.
@[expose] public section
def systemForms : SystemInstr → List Form
def userMsr (p : MandatoryPrefix) (r : Gpr) : RegImm .b64 → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
