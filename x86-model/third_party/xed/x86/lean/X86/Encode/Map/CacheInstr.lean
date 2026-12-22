





    op 0x0F18 [.memory, .digit 4, .has .movrs] [mem target]
    op 0x0FAE [.mandatory .np, .register, .digit 7, .has .mmxExt] []
    op 0x0FAE [.mandatory .np, .register, .digit 7, .has .sse] [] ++
    op 0x0FAE [.mandatory .p66, .memory, .digit 7, .has .clflushopt] [mem target]
  | .cldemote target => op 0x0F1C [.mandatory .np, .memory, .digit 0, .has .cldemote] [mem target]
  | .clflush target => op 0x0FAE [.mandatory .np, .memory, .digit 7, .has .clflush] [mem target]
  | .clflushopt target =>
  | .clwb target => op 0x0FAE [.mandatory .p66, .memory, .digit 6, .has .clwb] [mem target]
  | .clzero s asz => op 0x0F01 [.noRep, .modrm 0xFC, .has .clzero] [dataSeg s, addressSize asz]
  | .lfence => op 0x0FAE [.mandatory .np, .register, .digit 5, .has .sse2] []
  | .mcommit => op 0x0F01 [.mandatory .pF3, .modrm 0xFA, .has .mcommit] []
  | .mfence => op 0x0FAE [.mandatory .np, .register, .digit 6, .has .sse2] []
  | .pause => op 0x90 [.mandatory .pF3] []
  | .prefetch .it0 target => op 0x0F18 [.memory, .digit 7] [mem target]  -- PREFETCHIT0
  | .prefetch .it1 target => op 0x0F18 [.memory, .digit 6] [mem target]  -- PREFETCHIT1
  | .prefetch .none target => op 0x0F0D [.memory] [mem target]
  | .prefetch .nta target => op 0x0F18 [.memory, .digit 0] [mem target]  -- PREFETCHNTA
  | .prefetch .rst2 target =>  -- PREFETCHRST2
  | .prefetch .t0 target => op 0x0F18 [.memory, .digit 1] [mem target]  -- PREFETCHT0
  | .prefetch .t1 target => op 0x0F18 [.memory, .digit 2] [mem target]  -- PREFETCHT1
  | .prefetch .t2 target => op 0x0F18 [.memory, .digit 3] [mem target]  -- PREFETCHT2
  | .prefetch .w target => op 0x0F0D [.memory, .digit 1] [mem target]  -- PREFETCHW
  | .serialize => op 0x0F01 [.mandatory .np, .modrm 0xE8, .has .serialize] []
  | .sfence =>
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
/-! Forms of fences and cache control.
@[expose] public section
def cacheForms : CacheInstr → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
