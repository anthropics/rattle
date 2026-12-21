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

public import X86.Encode.GeneralField

/-! Forms of data transfer.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The forms of MOV with a bare address or a register in the opcode. -/
def shortMov : (sz : Size) → TwoOperands sz → List Form
  | sz, .reg (.low r) (.mem a) => onlyIf (r == .rax) (op 0xA0 [.noRex2] [opSizeOrByte sz, moffs a])
  | sz, .mem a (.reg (.low r)) => onlyIf (r == .rax) (op 0xA2 [] [opSizeOrByte sz, moffs a])
  | sz, .reg r (.imm v) =>
    onlyIf (sz == .b8) (op 0xB0 [] [opcodeReg r, unsigned v]) ++
    wide (fun s => op 0xB8 [] [opSize s, opcodeReg r, unsigned v]) sz
  | _, _ => []

def load (sz : Size) : TwoOperands sz → List Form
  | .reg dst src => op 0x8A [] [opSizeOrByte sz, reg dst, rmSource src]
  | .mem _ _ => []

def movrs (sz : Size) (x : List Operands) : List Form :=
  op 0x0F388A [.only64, .noRep, .has .movrs] x ++
  onlyIf (sz == .b8) (map4 0x048A [.only64, .noRep, .w .w0, .has .movrs] x) ++
  wide (fun _ => map4 0x048A [.only64, .noRep, .has .movrs] x) sz

/-- CBW, CWDE and CDQE. -/
def extendRax (sz : Size16Up) (dst : Gpr) : (half : Size) → RegMem half → List Form
  | half, .reg (.low src) =>
    onlyIf (half == (halfOf sz).size && dst == .rax && src == .rax) (op 0x98 [] [opSize sz])
  | _, _ => []

def movsxd (x : List Operands) : List Form :=
  op 0x63 [.only64, .w .w0, .register] x ++ op 0x63 [.intel, .only64, .w .w0, .memory] x

/-- MOVSXD from 32 bits. From memory AMD reads 32 bits at every operand size. -/
def extendDouble (x : List Operands) : Size16Up → List Form
  | .b16 => op 0x63 [.amd, .only64, .w .w0, .memory] (opSize .b16 :: x)
  | sz =>
    onlyIf (sz == .b64) (op 0x63 [.only64, .w .w1] x) ++
    op 0x63 [.amd, .only64, .w .w0, .memory] (opSize sz :: x) ++ movsxd (opSize sz :: x)

