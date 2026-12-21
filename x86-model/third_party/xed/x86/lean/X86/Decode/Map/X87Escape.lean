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
public import X86.Decode.SystemField

/-! The x87 escapes D8 to DF. Some register forms are undocumented aliases. SDM 2D A.5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

/-- The x87 unit records the opcode of this instruction; it does not for control instructions. -/
def x87Op (code : Nat) (conditions : List When) (read : DecodeM X87Numeric) : Line :=
  op code conditions do return .x87 (.numeric (← x87Opcode) (← read))

def rowD8 : List Line :=
  [x87Op 0xD8 [.memory, .digit 0] do return .arithSt0 .fadd (.mem .single (← mem)),  -- FADD
   x87Op 0xD8 [.memory, .digit 1] do return .arithSt0 .fmul (.mem .single (← mem)),  -- FMUL
   x87Op 0xD8 [.memory, .digit 2] do return .fcom (.mem .single (← mem)) .keep,  -- FCOM
   x87Op 0xD8 [.memory, .digit 3] do return .fcom (.mem .single (← mem)) .pop,  -- FCOMP
   x87Op 0xD8 [.memory, .digit 4] do return .arithSt0 .fsub (.mem .single (← mem)),  -- FSUB
   x87Op 0xD8 [.memory, .digit 5] do return .arithSt0 .fsubr (.mem .single (← mem)),  -- FSUBR
   x87Op 0xD8 [.memory, .digit 6] do return .arithSt0 .fdiv (.mem .single (← mem)),  -- FDIV
   x87Op 0xD8 [.memory, .digit 7] do return .arithSt0 .fdivr (.mem .single (← mem)),  -- FDIVR
   x87Op 0xD8 [.register, .digit 0] do return .arithSt0 .fadd (.reg (← stackPos)),  -- FADD
   x87Op 0xD8 [.register, .digit 1] do return .arithSt0 .fmul (.reg (← stackPos)),  -- FMUL
   x87Op 0xD8 [.register, .digit 2] do return .fcom (.reg (← stackPos)) .keep,  -- FCOM
   x87Op 0xD8 [.register, .digit 3] do return .fcom (.reg (← stackPos)) .pop,  -- FCOMP
   x87Op 0xD8 [.register, .digit 4] do return .arithSt0 .fsub (.reg (← stackPos)),  -- FSUB
   x87Op 0xD8 [.register, .digit 5] do return .arithSt0 .fsubr (.reg (← stackPos)),  -- FSUBR
   x87Op 0xD8 [.register, .digit 6] do return .arithSt0 .fdiv (.reg (← stackPos)),  -- FDIV
   x87Op 0xD8 [.register, .digit 7] do return .arithSt0 .fdivr (.reg (← stackPos))]  -- FDIVR

def rowD9 : List Line :=
  [x87Op 0xD9 [.memory, .digit 0] do return .fld (.mem (.short .single) (← mem)),  -- FLD
   x87Op 0xD9 [.memory, .digit 2] do return .fst (.mem .single (← mem)),  -- FST
   x87Op 0xD9 [.memory, .digit 3] do return .fstp (.mem (.short .single) (← mem)),  -- FSTP
   op 0xD9 [.memory, .digit 4] do return .x87 (.fldenv (← x87Layout) (← mem)),  -- FLDENV
   op 0xD9 [.memory, .digit 5] do return .x87 (.fldcw (← mem)),  -- FLDCW
   op 0xD9 [.memory, .digit 6] do return .x87 (.fnstenv (← x87Layout) (← mem)),  -- FNSTENV
   op 0xD9 [.memory, .digit 7] do return .x87 (.fnstcw (← mem)),  -- FNSTCW
   x87Op 0xD9 [.register, .digit 0] do return .fld (.reg (← stackPos)),  -- FLD
   x87Op 0xD9 [.register, .digit 1] do return .fxch (← stackPos),  -- FXCH
   x87Op 0xD9 [.modrm 0xD0] (pure .fnop),  -- FNOP
   x87Op 0xD9 [.register, .digit 3] do return .fstpnce (← stackPos),  -- FSTP
   x87Op 0xD9 [.modrm 0xE0] (pure .fchs),  -- FCHS
   x87Op 0xD9 [.modrm 0xE1] (pure .fabs),  -- FABS
   x87Op 0xD9 [.modrm 0xE4] (pure .ftst),  -- FTST
   x87Op 0xD9 [.modrm 0xE5] (pure .fxam),  -- FXAM
   x87Op 0xD9 [.modrm 0xE8] (pure (.fldConst .fld1)),  -- FLD1
   x87Op 0xD9 [.modrm 0xE9] (pure (.fldConst .fldl2t)),  -- FLDL2T
   x87Op 0xD9 [.modrm 0xEA] (pure (.fldConst .fldl2e)),  -- FLDL2E
   x87Op 0xD9 [.modrm 0xEB] (pure (.fldConst .fldpi)),  -- FLDPI
   x87Op 0xD9 [.modrm 0xEC] (pure (.fldConst .fldlg2)),  -- FLDLG2
   x87Op 0xD9 [.modrm 0xED] (pure (.fldConst .fldln2)),  -- FLDLN2
   x87Op 0xD9 [.modrm 0xEE] (pure (.fldConst .fldz)),  -- FLDZ
   x87Op 0xD9 [.modrm 0xF0] (pure .f2xm1),  -- F2XM1
   x87Op 0xD9 [.modrm 0xF1] (pure .fyl2x),  -- FYL2X
   x87Op 0xD9 [.modrm 0xF2] (pure (.trigonometric .fptan)),  -- FPTAN
   x87Op 0xD9 [.modrm 0xF3] (pure .fpatan),  -- FPATAN
   x87Op 0xD9 [.modrm 0xF4] (pure .fxtract),  -- FXTRACT
   x87Op 0xD9 [.modrm 0xF5] (pure (.fprem .fprem1)),  -- FPREM1
   x87Op 0xD9 [.modrm 0xF6] (pure .fdecstp),  -- FDECSTP
   x87Op 0xD9 [.modrm 0xF7] (pure .fincstp),  -- FINCSTP
   x87Op 0xD9 [.modrm 0xF8] (pure (.fprem .fprem)),  -- FPREM
   x87Op 0xD9 [.modrm 0xF9] (pure .fyl2xp1),  -- FYL2XP1
   x87Op 0xD9 [.modrm 0xFA] (pure .fsqrt),  -- FSQRT
   x87Op 0xD9 [.modrm 0xFB] (pure (.trigonometric .fsincos)),  -- FSINCOS
   x87Op 0xD9 [.modrm 0xFC] (pure .frndint),  -- FRNDINT
   x87Op 0xD9 [.modrm 0xFD] (pure .fscale),  -- FSCALE
   x87Op 0xD9 [.modrm 0xFE] (pure (.trigonometric .fsin)),  -- FSIN
   x87Op 0xD9 [.modrm 0xFF] (pure (.trigonometric .fcos))]  -- FCOS

def rowDA : List Line :=
  [x87Op 0xDA [.memory, .digit 0] do return .arithSt0 .fadd (.mem .int32 (← mem)),  -- FIADD
   x87Op 0xDA [.memory, .digit 1] do return .arithSt0 .fmul (.mem .int32 (← mem)),  -- FIMUL
   x87Op 0xDA [.memory, .digit 2] do return .fcom (.mem .int32 (← mem)) .keep,  -- FICOM
   x87Op 0xDA [.memory, .digit 3] do return .fcom (.mem .int32 (← mem)) .pop,  -- FICOMP
   x87Op 0xDA [.memory, .digit 4] do return .arithSt0 .fsub (.mem .int32 (← mem)),  -- FISUB
   x87Op 0xDA [.memory, .digit 5] do return .arithSt0 .fsubr (.mem .int32 (← mem)),  -- FISUBR
   x87Op 0xDA [.memory, .digit 6] do return .arithSt0 .fdiv (.mem .int32 (← mem)),  -- FIDIV
   x87Op 0xDA [.memory, .digit 7] do return .arithSt0 .fdivr (.mem .int32 (← mem)),  -- FIDIVR
   x87Op 0xDA [.register, .digit 0, .has .cmov, .has .fpu] do  -- FCMOVB
     return .fcmov .below (← stackPos),
   x87Op 0xDA [.register, .digit 1, .has .cmov, .has .fpu] do  -- FCMOVE
