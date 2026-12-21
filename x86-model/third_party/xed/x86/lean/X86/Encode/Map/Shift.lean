












      (opSizeOrByte sz :: ndd rm x :: k ++ [flagEffect e])) count
      (opSizeOrByte sz :: ndd rm x :: k)) count
      [opSize sz, ndd rm x, regGpr fill, imm8 k, flagEffect e]
      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr count]
      count
    counted (fun code k => op code [.digit (carryRotatePlace o)] (opSizeOrByte sz :: rm dst :: k))
    counted (fun code k => op code [.digit (shiftPlace o)] (opSizeOrByte sz :: rm dst :: k)) count
    counted (fun code k => promoted (0x0400 + code) [.digit (carryRotatePlace o)]
    counted (fun code k => promoted (0x0400 + code) [.digit (shiftPlace o)]
    op (0x0FA4 + doubleShiftPlace o) [] [opSize sz, rm dst, regGpr fill, imm8 k]
    op (0x0FA5 + doubleShiftPlace o) [] [opSize sz, rm dst, regGpr fill]
    promoted (0x0424 + doubleShiftPlace o) []
    promoted (0x04A5 + doubleShiftPlace o) [] [opSize sz, ndd rm x, regGpr fill, flagEffect e]
    vector (shiftxPrefix o) 0x0F38F7 [vexOrApx [.bmi2] .wig]
    vector .pF2 0x0F3AF0 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, rm src, imm8 count]
  | .carryRotate o sz (.inPlace dst) count =>
  | .carryRotate o sz x count =>
  | .cl => forms 0xD2 []
  | .doubleShift o sz (.inPlace dst) fill (.imm k) .set =>
  | .doubleShift o sz (.inPlace dst) fill .cl .set =>
  | .doubleShift o sz x fill (.imm k) e =>
  | .doubleShift o sz x fill .cl e =>
  | .imm k => onlyIf (k == 1#8) (forms 0xD0 []) ++ forms 0xC0 [imm8 k]
  | .left => 0  -- SHLD
  | .left => 2  -- RCL
  | .right => 3  -- RCR
  | .right => 8  -- SHRD
  | .rol => 0
  | .ror => 1
  | .rorx sz dst src count =>
  | .sar => .pF3  -- SARX
  | .sar => 7
  | .shift o sz (.inPlace dst) count .set =>
  | .shift o sz x count e =>
  | .shiftx o sz dst src count =>
  | .shl => .p66  -- SHLX
  | .shl => 4
  | .shr => .pF2  -- SHRX
  | .shr => 5
  | _ => []
  | _ => []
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
/-! Forms of shifts and rotates.
/-- By one, by a constant and by CL. `forms` takes the last opcode byte and the count. -/
@[expose] public section
def carryRotatePlace : Direction → Nat
def counted (forms : Nat → List Operands → List Form) : ShiftCount → List Form
def doubleShiftPlace : Direction → Nat
def legacyShift : Shift → List Form
def promotedShift : Shift → List Form
def shiftForms (i : Shift) : List Form := legacyShift i ++ promotedShift i
def shiftPlace : ShiftOp → Nat
def shiftxPrefix : PlainShift → MandatoryPrefix
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
