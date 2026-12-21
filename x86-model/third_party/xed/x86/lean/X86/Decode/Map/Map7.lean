





       [vexOrApx [.msrImm] .wig] do
       [vexOrApx [.userMsr] .w0] do
       [vexOrApx [.userMsr] .w0] do
     checkMsrImmW
     checkMsrImmW
     let src ← rmGpr
     let src ← rmGpr
     return .privileged (.rdmsrImm (← rmGpr) (← unsigned 32)),
     return .privileged (.wrmsrnsImm (← unsigned 32) src),
     return .system (.urdmsr (← rmGpr) (.imm (Bits.zext 64 (← unsigned 32))))]
     return .system (.uwrmsr (.imm (Bits.zext 64 (← unsigned 32))) src),
   given [.register, .digit 0, .only64] <| vector .pF2 0x07F6 [vexOrApx [.msrImm] .wig] do  -- RDMSR
   given [.register, .digit 0, .only64] <| vector .pF2 0x07F8  -- URDMSR
   given [.register, .digit 0, .only64] <| vector .pF3 0x07F8  -- UWRMSR
  [given [.register, .digit 0, .only64] <| vector .pF3 0x07F6  -- WRMSRNS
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
/-! VEX and EVEX map 7.
@[expose] public section
def map7Lines : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.Line
public import X86.Decode.SystemField
