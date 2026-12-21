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

public import X86.Decode.Line
public import X86.Decode.GeneralField

/-! One-byte opcodes. SDM 2D Table A-2.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0x : List Line :=
  [ops 0x00 2 [] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x02 2 [] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x04 2 [] do  -- ADD
     let sz ← opSizeOrByte
     return .arithmetic (.alu .add sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x06 [.not64] do return .segment (.pushSeg (← stackOpSize) .es),  -- PUSH
   op 0x07 [.not64] do return .segment (.popSeg (← stackOpSize) .es),  -- POP
   ops 0x08 2 [] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x0A 2 [] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x0C 2 [] do  -- OR
     let sz ← opSizeOrByte
     return .arithmetic (.alu .or sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x0E [.not64] do return .segment (.pushSeg (← stackOpSize) .cs)]  -- PUSH

def row1x : List Line :=
  [ops 0x10 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
   ops 0x12 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
   ops 0x14 2 [] do  -- ADC
     let sz ← opSizeOrByte
     return .arithmetic (.withCarry .adc sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
   op 0x16 [.not64] do return .segment (.pushSeg (← stackOpSize) .ss),  -- PUSH
   op 0x17 [.not64] do return .segment (.popSeg (← stackOpSize) .ss),  -- POP
   ops 0x18 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
   ops 0x1A 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
   ops 0x1C 2 [] do  -- SBB
     let sz ← opSizeOrByte
     return .arithmetic (.withCarry .sbb sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
   op 0x1E [.not64] do return .segment (.pushSeg (← stackOpSize) .ds),  -- PUSH
   op 0x1F [.not64] do return .segment (.popSeg (← stackOpSize) .ds)]  -- POP

def row2x : List Line :=
  [ops 0x20 2 [] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x22 2 [] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x24 2 [] do  -- AND
     let sz ← opSizeOrByte
     return .arithmetic (.alu .and sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x27 [.not64] (pure (.arithmetic (.decimalAdjust .sum))),  -- DAA
   ops 0x28 2 [] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x2A 2 [] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x2C 2 [] do  -- SUB
     let sz ← opSizeOrByte
     return .arithmetic (.alu .sub sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x2F [.not64] (pure (.arithmetic (.decimalAdjust .difference)))]  -- DAS

def row3x : List Line :=
  [ops 0x30 2 [] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x32 2 [] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x34 2 [] do  -- XOR
     let sz ← opSizeOrByte
     return .arithmetic (.alu .xor sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x37 [.not64] (pure (.arithmetic (.asciiAdjust .sum))),  -- AAA
   ops 0x38 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands regSource)),  -- CMP
   ops 0x3A 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- CMP
   ops 0x3C 2 [] do  -- CMP
     let sz ← opSizeOrByte
     return .arithmetic (.cmp sz (.reg (.low .rax) (.imm (← imm sz)))),
   op 0x3F [.not64] (pure (.arithmetic (.asciiAdjust .difference)))]  -- AAS

def row4x : List Line :=
  [ops 0x40 8 [.not64] do  -- INC
     return .arithmetic (.unary .inc (← opSize).size (.inPlace (.reg (← opcodeReg))) .set),
   ops 0x48 8 [.not64] do  -- DEC
     return .arithmetic (.unary .dec (← opSize).size (.inPlace (.reg (← opcodeReg))) .set)]

def row5x : List Line :=
  [ops 0x50 8 [] do return .stack (.push (← stackOpSize) (.reg (← opcodeReg))),  -- PUSH
   ops 0x58 8 [] do return .stack (.pop (← stackOpSize) (.reg (← opcodeReg)))]  -- POP

def row6x : List Line :=
  [op 0x60 [.not64] do return .stack (.pusha (← opSize16or32)),  -- PUSHA
   op 0x61 [.not64] do return .stack (.popa (← opSize16or32)),  -- POPA
   op 0x62 [.not64] do return .far (.bound (← opSize16or32) (← regGpr) (← mem)),  -- BOUND
   op 0x63 [.only64, .w .w1] do  -- MOVSXD
     return .move (.extend .signed .b64 (← regGpr) .b32 (← rm)),
   op 0x63 [.only64, .w .w0, .register] do  -- MOVSXD
     let sz ← opSize
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
   op 0x63 [.intel, .only64, .w .w0, .memory] do  -- MOVSXD
     let sz ← opSize
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
   -- From memory AMD reads 32 bits at every operand size.
   op 0x63 [.amd, .only64, .w .w0, .memory] do  -- MOVSXD
     return .move (.extend .signed (← opSize) (← regGpr) .b32 (← rm)),
   op 0x63 [.not64] do return .segment (.arpl (← rm) (← regGpr)),  -- ARPL
   op 0x68 [] do  -- PUSH
     let sz ← stackOpSize
     return .stack (.push sz (.imm (← imm sz.size))),
   op 0x69 [] do  -- IMUL
     let sz ← opSize
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← imm sz.size) .set),
   op 0x6A [] do  -- PUSH
     let sz ← stackOpSize
     return .stack (.push sz (.imm (← signedImm8 sz.size))),
   op 0x6B [] do  -- IMUL
     let sz ← opSize
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← signedImm8 sz.size) .set),
   ops 0x6C 2 [] do return .port (.ins (← portSize) (← addressSize) (← times)),  -- INS
   ops 0x6E 2 [] do  -- OUTS
     return .port (.outs (← portSize) (← dataSeg) (← addressSize) (← times))]

def row7x : List Line :=
  [ops 0x70 16 [] do return .branch (.jcc (← cond) (← branchOpSize) (← signedFor .b8))]  -- Jcc

def row8x : List Line :=
  [ops 0x80 2 [.digit 0] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 1] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
   ops 0x80 2 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
   ops 0x80 2 [.digit 4] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 5] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 6] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 7] do  -- CMP
     return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands fullImm)),
   op 0x82 [.digit 0, .not64] do  -- ADD
     return .arithmetic (.alu .add .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 1, .not64] do  -- OR
     return .arithmetic (.alu .or .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 2, .not64] do  -- ADC
     return .arithmetic (.withCarry .adc .b8 (.inPlace (← rmwOperands fullImm))),
   op 0x82 [.digit 3, .not64] do  -- SBB
     return .arithmetic (.withCarry .sbb .b8 (.inPlace (← rmwOperands fullImm))),
   op 0x82 [.digit 4, .not64] do  -- AND
     return .arithmetic (.alu .and .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 5, .not64] do  -- SUB
     return .arithmetic (.alu .sub .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 6, .not64] do  -- XOR
     return .arithmetic (.alu .xor .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 7, .not64] do return .arithmetic (.cmp .b8 (← rmOperands fullImm)),  -- CMP
   op 0x83 [.digit 0] do  -- ADD
     return .arithmetic (.alu .add (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 1] do  -- OR
     return .arithmetic (.alu .or (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSize).size (.inPlace (← rmwOperands byteImm))),
   op 0x83 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSize).size (.inPlace (← rmwOperands byteImm))),
   op 0x83 [.digit 4] do  -- AND
     return .arithmetic (.alu .and (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 5] do  -- SUB
     return .arithmetic (.alu .sub (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 6] do  -- XOR
     return .arithmetic (.alu .xor (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 7] do return .arithmetic (.cmp (← opSize).size (← rmOperands byteImm)),  -- CMP
   ops 0x84 2 [] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← regSource)),  -- TEST
   ops 0x86 2 [] do return .exchange (.xchg (← opSizeOrByte) (← exchanged) (← reg)),  -- XCHG
   ops 0x88 2 [] do return .move (.mov (← opSizeOrByte) (← rmOperands regSource)),  -- MOV
   ops 0x8A 2 [] do return .move (.mov (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- MOV
