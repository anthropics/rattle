







      [cond c, opSize32or64 sz, mem dst, regGpr compared, vvvvGpr addend]
      [opSize32or64 sz, mem dst, regGpr src]
    exchangeWithRax sz left right ++ op 0x86 [] [opSizeOrByte sz, exchanged left, reg right]
    let conditions := if (register left).number % 8 == 0 then [When.noRep, .rexB] else []
    onlyIf (right == .rax) (wide (fun s => op 0x90 conditions [opSize s, opcodeReg left]) sz)
    vectorIf [.only64] .p66 0x0F38E0 [vexOrApx [.cmpccxadd] .wig]
    withApx 0x0F38FC 0x04FC [.mandatory (raoPrefix o), .has .raoInt]
  | .aadd => .np
  | .aand => .p66
  | .aor => .pF2
  | .axor => .pF3
  | .cmpccxadd c sz dst compared addend =>
  | .cmpxchg sz dst src => op 0x0FB0 [] [opSizeOrByte sz, rmwDest dst, reg src]
  | .cmpxchg8b16b .b32 l dst => op 0x0FC7 [.w .size32, .digit 1] [lock l, mem dst]  -- CMPXCHG8B
  | .cmpxchg8b16b .b64 l dst => op 0x0FC7 [.w .size64, .digit 1] [lock l, mem dst]  -- CMPXCHG16B
  | .rao o sz dst src =>
  | .xadd sz dst src => op 0x0FC0 [] [opSizeOrByte sz, rmwDest dst, reg src]
  | .xchg sz left right =>
  | _, _, _ => []
  | sz, .reg left, .low right =>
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
/-! Forms of exchanges and atomic updates.
/-- Opcode 90 is NOP unless a prefix extends its register. -/
@[expose] public section
def exchangeForms : Exchange → List Form
def exchangeWithRax : (sz : Size) → RegMem sz → Reg sz → List Form
def raoPrefix : RaoOp → MandatoryPrefix
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
