

















    (toRm : (RegImm sz → Operands) → Operands) : List Form :=
    countReg 0x40 sz dst ++ op 0xFE [.digit 0] [opSizeOrByte sz, rmwDest dst]
    countReg 0x48 sz dst ++ op 0xFE [.digit 1] [opSizeOrByte sz, rmwDest dst]
    List Form :=
    List Form :=
    map4 0x0466 [.mandatory (adxPrefix o), .has .adx] [opSize32or64 sz, gprDest dst, rm src]
    op 0x0F38F6 [.mandatory (adxPrefix o), .has .adx] [opSize32or64 sz, regGpr dst, rm src]
    op 0x69 [] [opSize sz, regGpr dst, rm src, imm sz.size factor]
    op 0x6B [] [opSize sz, regGpr dst, rm src, signedImm8 sz.size factor] ++
    op 0x84 [] [opSizeOrByte sz, rm left, regSource right] ++ testRax sz left right ++
    op 0xF6 [.digit 0] [opSizeOrByte sz, rm left, fullImm right]
    promoted 0x0484 [] [opSizeOrByte sz, rm left, regSource right, dfv g] ++
    promoted 0x04F6 [.digit 0] [opSizeOrByte sz, rm left, fullImm right, dfv g]
    vector .pF2 0x0F38F6 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr high, vvvvGpr low, rm src]
  onlyIf (sz == .b8) (op 0x82 [.digit n, .not64] [toRm fullImm])
  op (8 * n) [] [opSizeOrByte sz, toRm regSource] ++
  op 0x80 [.digit n] [opSizeOrByte sz, toRm fullImm] ++
  promoted (0x0400 + 8 * n) [] (opSizeOrByte sz :: rmOperands regSource x :: rest) ++
  promoted 0x0469 [] (opSize sz :: x ++ [imm sz.size factor, flagEffect e])
  promoted 0x046B [] (opSize sz :: x ++ [signedImm8 sz.size factor, flagEffect e]) ++
  promoted 0x0480 [.digit n] (opSizeOrByte sz :: rmOperands fullImm x :: rest)
  toReg (fun parts => promoted (0x0402 + 8 * n) [] (parts ++ rest)) sz x ++
  toReg (op (8 * n + 2) []) sz x ++
  wide (fun s => op 0x83 [.digit n] [opSize s, toRm byteImm]) sz ++
  wide (fun s => promoted 0x0483 [.digit n] (opSize s :: rmOperands byteImm x :: rest)) sz ++
  withRax (8 * n + 4) sz x ++
  | .aad base => op 0xD5 [.not64] [imm8 base]
  | .aam base => op 0xD4 [.not64] [imm8 base]
  | .adc => 2
  | .adcx => .p66
  | .add => 0
  | .adox => .pF3
  | .adx o sz (.inPlace dst) src =>
  | .adx o sz dst src =>
  | .alu o sz (.inPlace x) .set => twoOperand (aluPlace o) sz (unlocked x) (rmwOperands · x)
  | .alu o sz x e => promotedTwoOperand (aluPlace o) sz (sources x) [nddOperands x, flagEffect e]
  | .and => 4
  | .asciiAdjust .difference => op 0x3F [.not64] []  -- AAS
  | .asciiAdjust .sum => op 0x37 [.not64] []  -- AAA
  | .ccmp g sz x => promotedTwoOperand 7 sz x [dfv g]
  | .cmp sz x => twoOperand 7 sz x (rmOperands · x)
  | .ctest g sz left right =>
  | .decimalAdjust .difference => op 0x2F [.not64] []  -- DAS
  | .decimalAdjust .sum => op 0x27 [.not64] []  -- DAA
  | .div .signed sz src .set => op 0xF6 [.digit 7] [opSizeOrByte sz, rm src]  -- IDIV
  | .div .signed sz src e => promoted 0x04F6 [.digit 7] [opSizeOrByte sz, rm src, flagEffect e]
  | .div .unsigned sz src .set => op 0xF6 [.digit 6] [opSizeOrByte sz, rm src]
  | .div .unsigned sz src e => promoted 0x04F6 [.digit 6] [opSizeOrByte sz, rm src, flagEffect e]
  | .imul sz (.inPlace dst) src .set => op 0x0FAF [] [opSize sz, regGpr dst, rm src]
  | .imul sz dst src e => promoted 0x04AF [] [opSize sz, gprDest dst, rm src, flagEffect e]
  | .imulImm sz dst src factor .set =>
  | .imulImm sz dst src factor e => multiplyBy sz [regGpr dst, rm src] factor e
  | .imulzu dst src factor e => multiplyBy .b16 [nd, regGpr dst, rm src] factor e
  | .mem _ _ => []
  | .mem _ _ => []
  | .mul .signed sz src .set => op 0xF6 [.digit 5] [opSizeOrByte sz, rm src]  -- IMUL
  | .mul .signed sz src e => promoted 0x04F6 [.digit 5] [opSizeOrByte sz, rm src, flagEffect e]
  | .mul .unsigned sz src .set => op 0xF6 [.digit 4] [opSizeOrByte sz, rm src]
  | .mul .unsigned sz src e => promoted 0x04F6 [.digit 4] [opSizeOrByte sz, rm src, flagEffect e]
  | .mulx sz high low src =>
  | .not sz (.inPlace dst) => op 0xF6 [.digit 2] [opSizeOrByte sz, rmwDest dst]
  | .not sz x => promoted 0x04F6 [.digit 2] [opSizeOrByte sz, ndd rmwDest x]
  | .or => 1
  | .reg left right => forms [opSizeOrByte sz, reg left, rmSource right]
  | .reg r => wide (fun s => op code [.not64] [opSize s, opcodeReg r]) sz
  | .sbb => 3
  | .sub => 5
  | .test sz left right =>
  | .unary .dec sz (.inPlace dst) .set =>
  | .unary .dec sz x e => promoted 0x04FE [.digit 1] [opSizeOrByte sz, ndd rmwDest x, flagEffect e]
  | .unary .inc sz (.inPlace dst) .set =>
  | .unary .inc sz x e => promoted 0x04FE [.digit 0] [opSizeOrByte sz, ndd rmwDest x, flagEffect e]
  | .unary .neg sz (.inPlace dst) .set => op 0xF6 [.digit 3] [opSizeOrByte sz, rmwDest dst]
  | .unary .neg sz x e => promoted 0x04F6 [.digit 3] [opSizeOrByte sz, ndd rmwDest x, flagEffect e]
  | .withCarry o sz (.inPlace x) => twoOperand (carryPlace o) sz (unlocked x) (rmwOperands · x)
  | .withCarry o sz x => promotedTwoOperand (carryPlace o) sz (sources x) [nddOperands x]
  | .xor => 6
  | _ => []
  | _ => []
  | _, _ => []
  | _, _, _ => []
  | sz, .reg (.low r) (.imm v) => onlyIf (r == .rax) (op code [] [opSizeOrByte sz, imm sz v])
  | sz, .reg r, .imm v => withRax 0xA8 sz (.reg r (.imm v))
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
/-! Forms of arithmetic, logic and comparison.
/-- `toRm` writes `x`, given how to write its right operand. -/
/-- The place of an operation among ADD, OR, ADC, SBB, AND, SUB, XOR and CMP. -/
@[expose] public section
def adxPrefix : AdxOp → MandatoryPrefix
def aluPlace : AluOp → Nat
def arithmeticForms (i : Arithmetic) : List Form := legacyArithmetic i ++ promotedArithmetic i
def carryPlace : CarryOp → Nat
def countReg (code : Nat) (sz : Size) : RmwDest sz → List Form
def legacyArithmetic : Arithmetic → List Form
def multiplyBy (sz : Size16Up) (x : List Operands) (factor : Bits sz.bits) (e : FlagEffect) :
def promotedArithmetic : Arithmetic → List Form
def promotedTwoOperand (n : Nat) (sz : Size) (x : TwoOperands sz) (rest : List Operands) :
def testRax : (sz : Size) → RegMem sz → RegImm sz → List Form
def toReg (forms : List Operands → List Form) (sz : Size) : TwoOperands sz → List Form
def twoOperand (n : Nat) (sz : Size) (x : TwoOperands sz)
def withRax (code : Nat) : (sz : Size) → TwoOperands sz → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
