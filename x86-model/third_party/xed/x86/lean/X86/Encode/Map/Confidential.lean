






    keyLockerOp 0x0F38DC [.register] [vecReg first, vecRm second]
    op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] [needing (.fails (.has .hypervisor))] ++
    op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] [needing (.holds .amd)]
    op 0x0F01 [.mandatory .pF2, .modrm 0xFF, .has .snp] [dataSeg s, addressSize asz]
  op code (.mandatory .pF3 :: .has .keyLocker :: conditions)
  | .encls => op 0x0F01 [.mandatory .np, .modrm 0xCF, .has .sgx] []
  | .enclu => op 0x0F01 [.mandatory .np, .modrm 0xD7, .has .sgx] []
  | .getsec => op 0x0F37 [.mandatory .np, .has .smx] []
  | .keyLocker (.loadiwkey first second) =>
  | .keyLocker .aesdec128kl => keyLockerOp 0x0F38DD [.memory] [anyMemory]
  | .keyLocker .aesdec256kl => keyLockerOp 0x0F38DF [.memory] [anyMemory]
  | .keyLocker .aesdecwide128kl => keyLockerOp 0x0F38D8 [.memory, .digit 1] [anyMemory]
  | .keyLocker .aesdecwide256kl => keyLockerOp 0x0F38D8 [.memory, .digit 3] [anyMemory]
  | .keyLocker .aesenc128kl => keyLockerOp 0x0F38DC [.memory] [anyMemory]
  | .keyLocker .aesenc256kl => keyLockerOp 0x0F38DE [.memory] [anyMemory]
  | .keyLocker .aesencwide128kl => keyLockerOp 0x0F38D8 [.memory, .digit 0] [anyMemory]
  | .keyLocker .aesencwide256kl => keyLockerOp 0x0F38D8 [.memory, .digit 2] [anyMemory]
  | .keyLocker .encodekey128 => keyLockerOp 0x0F38FA [.register] [anyRegister]
  | .keyLocker .encodekey256 => keyLockerOp 0x0F38FB [.register] [anyRegister]
  | .pbndkb => op 0x0F01 [.only64, .mandatory .np, .modrm 0xC7, .has .pbndkb] []
  | .pconfig => op 0x0F01 [.mandatory .np, .modrm 0xC5, .has .pconfig] []
  | .pvalidate s asz =>
  | .snp .psmash => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFF, .has .snp] []
  | .snp .rmpadjust => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFE, .has .snp] []
  | .snp .rmpquery => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFD, .has .rmpquery] []
  | .snp .rmpread => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xFD, .has .rmpread] []
  | .snp .rmpupdate => op 0x0F01 [.mandatory .pF2, .modrm 0xFE, .has .snp] []
  | .tdcall =>  -- Under a hypervisor Intel may reject it.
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
/-! Forms for enclaves, trusted launch, memory encryption and wrapped keys.
@[expose] public section
def confidentialForms : Confidential → List Form
def keyLockerOp (code : Nat) (conditions : List When) : List Operands → List Form :=
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
