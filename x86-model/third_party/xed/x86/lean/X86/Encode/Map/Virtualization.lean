








    op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .skinit] []
    op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svm] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svmLock] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .skinit] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svm] [needing (.fails (.has .svmLock))]
    op 0x0F78 [.mandatory .np, .has .vmx] [modeSize sz, rm dst, regGpr field]
    op 0x0F79 [.mandatory .np, .has .vmx] [modeSize sz, regGpr field, rm src]
  map4 moved [.mandatory .pF3, .has .vmx, .memory] x
  op 0x0FC7 [.mandatory p, .memory, .digit n, .has .vmx] [mem a]
  op code [.mandatory .p66, .has .vmx, .memory] x ++
  | .clgi => op 0x0F01 [.mandatory .np, .modrm 0xDD, .has .svm] []
  | .enclv => op 0x0F01 [.mandatory .np, .modrm 0xC0, .has .vmx] []
  | .invept kind descriptor => invalidation 0x0F3880 0x04F0 [regGpr kind, mem descriptor]
  | .invvpid kind descriptor => invalidation 0x0F3881 0x04F1 [regGpr kind, mem descriptor]
  | .seamcall => op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCF, .has .vmx] []
  | .seamops => op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCE, .has .vmx] []
  | .seamret => op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCD, .has .vmx] []
  | .skinit =>
  | .stgi =>
  | .vmcall => op 0x0F01 [.mandatory .np, .modrm 0xC1, .has .vmx] []
  | .vmclear pointer => vmxPointer .p66 6 pointer
  | .vmfunc => op 0x0F01 [.mandatory .np, .modrm 0xD4, .has .vmx] []
  | .vmlaunch => op 0x0F01 [.mandatory .np, .modrm 0xC2, .has .vmx] []
  | .vmload asz => op 0x0F01 [.mandatory .np, .modrm 0xDA, .has .svm] [addressSize asz]
  | .vmmcall => op 0x0F01 [.mandatory .np, .modrm 0xD9, .has .svm] []
  | .vmptrld pointer => vmxPointer .np 6 pointer
  | .vmptrst dst => vmxPointer .np 7 dst
  | .vmread sz dst field =>
  | .vmresume => op 0x0F01 [.mandatory .np, .modrm 0xC3, .has .vmx] []
  | .vmrun asz => op 0x0F01 [.mandatory .np, .modrm 0xD8, .has .svm] [addressSize asz]
  | .vmsave asz => op 0x0F01 [.mandatory .np, .modrm 0xDB, .has .svm] [addressSize asz]
  | .vmwrite sz field src =>
  | .vmxoff => op 0x0F01 [.mandatory .np, .modrm 0xC4, .has .vmx] []
  | .vmxon pointer => vmxPointer .pF3 6 pointer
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
/-! Forms of the instructions of VMX and SVM.
@[expose] public section
def invalidation (code moved : Nat) (x : List Operands) : List Form :=
def svmForms : SvmOp → List Form
def vmxForms : VmxOp → List Form
def vmxPointer (p : MandatoryPrefix) (n : Nat) (a : Address) : List Form :=
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.SystemField
