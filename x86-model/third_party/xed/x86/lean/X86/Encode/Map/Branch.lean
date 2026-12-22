






    onlyIf (popBytes == 0#16) (op 0xC3 [] [branchOpSize sz]) ++
    op 0x0F80 [] [branchOpSize sz, cond c, signedFor sz.size offset]
    op 0x70 [] [cond c, branchOpSize sz, signedFor .b8 offset] ++
    op 0xC2 [] [branchOpSize sz, unsigned popBytes]
    op 0xE3 [] [addressSize asz, branchOpSize sz, signedFor .b8 offset]
    op 0xE9 [] [branchOpSize sz, signedFor sz.size offset]
    op 0xEB [] [branchOpSize sz, signedFor .b8 offset] ++
    op 0xFF [.digit 2] [tracking t, branchOpSize sz, rm target]
  | .call sz offset => op 0xE8 [] [branchOpSize sz, signedFor sz.size offset]
  | .callIndirect t sz target =>  -- CALL
  | .jcc c sz offset =>
  | .jmp sz offset =>
  | .jmpabs target => op 0xA1 [.mandatory .np, .rex2, .w .w0] [unsigned target]
  | .jmpIndirect t sz target => op 0xFF [.digit 4] [tracking t, branchOpSize sz, rm target]  -- JMP
  | .jrcxz asz sz offset =>  -- JRCXZ JCXZ JECXZ
  | .loop => op 0xE2 [] x
  | .loop o asz sz offset => loops [addressSize asz, branchOpSize sz, signedFor .b8 offset] o
  | .loope => op 0xE1 [] x ++ op 0xE0 [.amd, .mandatory .pF3] x
  | .loopne => op 0xE0 [] x ++ op 0xE1 [.amd, .mandatory .pF2] x
  | .ret sz popBytes =>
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
/-! Forms of near jumps, calls and returns.
/-- On AMD, F3 turns LOOPNE into LOOPE and F2 does the reverse. -/
@[expose] public section
def branchForms : Branch → List Form
def loops (x : List Operands) : LoopOp → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
