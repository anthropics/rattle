





      [rmGpr dst, unsigned index]
      [rmGpr src, unsigned index]
    let parts := [regGpr kind, mem descriptor]
    map4 0x04F2 [.mandatory .pF3, .memory, .has .invpcid] parts
    op 0x0F07 [.only64] [opSize32or64 sz] ++ onlyIf (sz == .b32) (op 0x0F07 [.amd, .not64] [])
    op 0x0F20 [] [rmGpr dst, controlReg cr] ++ op 0x0F20 [] [rmGpr dst, lockedControlReg cr]  -- MOV
    op 0x0F22 [] [controlReg cr, rmGpr src] ++ op 0x0F22 [] [lockedControlReg cr, rmGpr src]  -- MOV
    op 0x0F3882 [.mandatory .p66, .memory, .has .invpcid] parts ++
    vectorIf [.register, .digit 0, .only64] .pF2 0x07F6 [vexOrApx [.msrImm] .wig]
    vectorIf [.register, .digit 0, .only64] .pF3 0x07F6 [vexOrApx [.msrImm] .wig]
  | .clac => op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] []
  | .clts => op 0x0F06 [] []
  | .erets => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred] []
  | .eretu => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred] []
  | .hlt => op 0xF4 [] []
  | .hreset => op 0x0F3AF0 [.mandatory .pF3, .has .hreset] [inReg (.plain 0), anyRegister, imm8 0#8]
  | .invd => op 0x0F08 [] []
  | .invlpg target => op 0x0F01 [.memory, .digit 7] [mem target]
  | .invlpga asz => op 0x0F01 [.mandatory .np, .modrm 0xDF, .has .svm] [addressSize asz]
  | .invlpgb asz => op 0x0F01 [.mandatory .np, .modrm 0xFE, .has .invlpgb] [addressSize asz]
  | .invpcid kind descriptor =>
  | .lgdt sz src => op 0x0F01 [.memory, .digit 2] [tableOpSize sz, mem src]
  | .lidt sz src => op 0x0F01 [.memory, .digit 3] [tableOpSize sz, mem src]
  | .lkgs selector => op 0x0F00 [.only64, .mandatory .pF2, .digit 6, .has .lkgs] [rm selector]
  | .lldt selector => op 0x0F00 [.digit 2] [rm selector]
  | .lmsw src => op 0x0F01 [.digit 6] [rm src]
  | .ltr selector => op 0x0F00 [.digit 3] [rm selector]
  | .movFromCr dst cr =>
  | .movFromDr dst dr => op 0x0F21 [] [rmGpr dst, debugReg dr]  -- MOV
  | .movToCr cr src =>
  | .movToDr dr src => op 0x0F23 [] [debugReg dr, rmGpr src]  -- MOV
  | .rdmsr => op 0x0F32 [] []
  | .rdmsrImm dst index =>  -- RDMSR
  | .rdmsrlist => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xC6, .has .msrlist] []
  | .repneWbinvd => op 0x0F09 [.mandatory .pF2, .has .wbnoinvd] []
  | .stac => op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] []
  | .swapgs => op 0x0F01 [.only64, .modrm 0xF8] []
  | .sysexit sz => op 0x0F35 [.has .sep] [opSize32or64 sz]
  | .sysret sz =>
  | .tlbsync => op 0x0F01 [.mandatory .np, .modrm 0xFF, .has .invlpgb] []
  | .wbinvd => op 0x0F09 [] []
  | .wbnoinvd => op 0x0F09 [.mandatory .pF3, .has .wbnoinvd] []
  | .wrmsr => op 0x0F30 [] []
  | .wrmsrlist => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xC6, .has .msrlist] []
  | .wrmsrns => op 0x0F01 [.mandatory .np, .modrm 0xC6, .has .wrmsrns] []
  | .wrmsrnsImm index src =>  -- WRMSRNS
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
/-! Forms of instructions that run only at privilege level 0.
@[expose] public section
def privilegedForms : Privileged → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
