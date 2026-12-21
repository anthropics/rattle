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

/-! Forms of arithmetic, logic and comparison.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The place of an operation among ADD, OR, ADC, SBB, AND, SUB, XOR and CMP. -/
def aluPlace : AluOp → Nat
  | .add => 0
  | .or => 1
  | .and => 4
  | .sub => 5
  | .xor => 6

def carryPlace : CarryOp → Nat
  | .adc => 2
  | .sbb => 3

def withRax (code : Nat) : (sz : Size) → TwoOperands sz → List Form
  | sz, .reg (.low r) (.imm v) => onlyIf (r == .rax) (op code [] [opSizeOrByte sz, imm sz v])
  | _, _ => []

def toReg (forms : List Operands → List Form) (sz : Size) : TwoOperands sz → List Form
  | .reg left right => forms [opSizeOrByte sz, reg left, rmSource right]
  | .mem _ _ => []

/-- `toRm` writes `x`, given how to write its right operand. -/
def twoOperand (n : Nat) (sz : Size) (x : TwoOperands sz)
    (toRm : (RegImm sz → Operands) → Operands) : List Form :=
  op (8 * n) [] [opSizeOrByte sz, toRm regSource] ++
  toReg (op (8 * n + 2) []) sz x ++
  wide (fun s => op 0x83 [.digit n] [opSize s, toRm byteImm]) sz ++
  withRax (8 * n + 4) sz x ++
  op 0x80 [.digit n] [opSizeOrByte sz, toRm fullImm] ++
  onlyIf (sz == .b8) (op 0x82 [.digit n, .not64] [toRm fullImm])

def promotedTwoOperand (n : Nat) (sz : Size) (x : TwoOperands sz) (rest : List Operands) :
    List Form :=
  promoted (0x0400 + 8 * n) [] (opSizeOrByte sz :: rmOperands regSource x :: rest) ++
  toReg (fun parts => promoted (0x0402 + 8 * n) [] (parts ++ rest)) sz x ++
  wide (fun s => promoted 0x0483 [.digit n] (opSize s :: rmOperands byteImm x :: rest)) sz ++
  promoted 0x0480 [.digit n] (opSizeOrByte sz :: rmOperands fullImm x :: rest)

def adxPrefix : AdxOp → MandatoryPrefix
  | .adcx => .p66
  | .adox => .pF3
