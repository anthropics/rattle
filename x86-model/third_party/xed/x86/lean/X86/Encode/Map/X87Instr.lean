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

public import X86.Encode.SystemField

/-! Forms of x87 instructions. `bits` are the opcode bits that the x87 unit records.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def inMemory (bits : Bits 11) (code n : Nat) (a : Address) : List Form :=
  op code [.memory, .digit n] [x87Opcode bits, mem a]

def onStack (bits : Bits 11) (code n : Nat) (i : StackPos) : List Form :=
  op code [.register, .digit n] [x87Opcode bits, stackPos i]

def withCmov (bits : Bits 11) (code n : Nat) (i : StackPos) : List Form :=
  op code [.register, .digit n, .has .cmov, .has .fpu] [x87Opcode bits, stackPos i]

def fisttp (bits : Bits 11) (code : Nat) (a : Address) : List Form :=
  op code [.memory, .digit 1, .has .sse3] [x87Opcode bits, mem a]

def x87Fixed (bits : Bits 11) (code modrm : Nat) : List Form :=
  op code [.modrm modrm] [x87Opcode bits]

/-- The opcode of arithmetic on a memory format. Loads and stores use the next opcode. -/
def formatCode : ShortFormat → Nat
  | .single => 0xD8
  | .int32 => 0xDA
  | .double => 0xDC
  | .int16 => 0xDE

def st0Place : X87Op → Nat
  | .fadd => 0  -- FIADD
  | .fmul => 1  -- FIMUL
  | .fsub => 4  -- FISUB
  | .fsubr => 5  -- FISUBR
  | .fdiv => 6  -- FIDIV
  | .fdivr => 7  -- FIDIVR

def stiPlace : X87Op → Nat
  | .fadd => 0  -- FADDP
  | .fmul => 1  -- FMULP
  | .fsub => 5  -- FSUBP
  | .fsubr => 4  -- FSUBRP
  | .fdiv => 7  -- FDIVP
  | .fdivr => 6  -- FDIVRP

def numericForms (bits : Bits 11) : X87Numeric → List Form
  | .fld (.reg src) => onStack bits 0xD9 0 src
  | .fld (.mem (.short f) src) => inMemory bits (formatCode f + 1) 0 src  -- FILD
  | .fld (.mem .extended src) => inMemory bits 0xDB 5 src
  | .fld (.mem .int64 src) => inMemory bits 0xDF 5 src  -- FILD
  | .fld (.mem .bcd src) => inMemory bits 0xDF 4 src  -- FBLD
  | .fldConst .fldz => x87Fixed bits 0xD9 0xEE
  | .fldConst .fld1 => x87Fixed bits 0xD9 0xE8
  | .fldConst .fldpi => x87Fixed bits 0xD9 0xEB
  | .fldConst .fldl2t => x87Fixed bits 0xD9 0xE9
  | .fldConst .fldl2e => x87Fixed bits 0xD9 0xEA
  | .fldConst .fldlg2 => x87Fixed bits 0xD9 0xEC
