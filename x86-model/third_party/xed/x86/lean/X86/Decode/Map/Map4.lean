
















       (.alu .add (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
       (.alu .add (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
       (.alu .and (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
       (.alu .and (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
       (.alu .or (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
       (.alu .or (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect))]
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
       (.alu .sub (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
       (.alu .sub (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
       (.alu .xor (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
       (.alu .xor (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
       (.doubleShift .left (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect)),
       (.doubleShift .right (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect))]
       (.withCarry .adc (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource)))),
       (.withCarry .sbb (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))))]
     let (first, second) ← registerPair
     let (first, second) ← registerPair
     let left ← reg
     let left ← rm
     let left ← rm
     let left ← rm
     let right ← fullImm
     let right ← fullImm
     let right ← regSource
     let right ← rmSource
     let src ← rmGpr
     let sz ← opSize
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let sz ← opSizeOrByte
     let v ← rmOperands byteImm
     let v ← rmOperands fullImm
     let v ← rmOperands regSource
     require (first != second)
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic
     return .arithmetic (.adx .adcx (← opSize32or64) (← gprDest) (← rm)),
     return .arithmetic (.adx .adox (← opSize32or64) (← gprDest) (← rm)),
     return .arithmetic (.ccmp (← dfv) sz (.reg left right))]
     return .arithmetic (.ccmp (← dfv) sz v),
     return .arithmetic (.ccmp (← dfv) sz v),
     return .arithmetic (.ccmp (← dfv) sz.size v),
     return .arithmetic (.ctest (← dfv) sz left right),
     return .arithmetic (.ctest (← dfv) sz left right),
     return .arithmetic (.ctest (← dfv) sz left right),
     return .arithmetic (.div .signed (← opSizeOrByte) (← rm) (← flagEffect)),
     return .arithmetic (.div .unsigned (← opSizeOrByte) (← rm) (← flagEffect)),
     return .arithmetic (.imul (← opSize) (← gprDest) (← rm) (← flagEffect))]
     return .arithmetic (.mul .signed (← opSizeOrByte) (← rm) (← flagEffect)),
     return .arithmetic (.mul .unsigned (← opSizeOrByte) (← rm) (← flagEffect)),
     return .arithmetic (.not (← opSizeOrByte) (← ndd rmwDest)),
     return .arithmetic (.unary .dec (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
     return .arithmetic (.unary .inc (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
     return .arithmetic (.unary .neg (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
     return .arithmetic (.withCarry .adc (← opSize).size (← nddOperands (← rmOperands byteImm))),
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
     return .arithmetic (.withCarry .sbb (← opSize).size (← nddOperands (← rmOperands byteImm))),
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
     return .bitOps (.countZeros .high (← opSize) (← regGpr) (← rm) (← flagEffect)),
     return .bitOps (.countZeros .low (← opSize) (← regGpr) (← rm) (← flagEffect)),
     return .bitOps (.crc32 (← opSizeOrByte) (← regGpr) (← rm)),
     return .bitOps (.popcnt (← opSize) (← regGpr) (← rm) (← flagEffect)),
     return .cet (.wrss (← opSize32or64) (← mem) (← regGpr)),
     return .cet (.wruss (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .aadd (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .aand (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .aor (← opSize32or64) (← mem) (← regGpr)),
     return .exchange (.rao .axor (← opSize32or64) (← mem) (← regGpr)),
     return .move (.enqcmd .enqcmd (← regGpr) (← mem)),
     return .move (.enqcmd .enqcmds (← regGpr) (← mem)),
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
     return .move (.movdir64b (← regGpr) (← mem)),
     return .move (.movdiri (← opSize32or64) (← mem) (← regGpr)),
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
     return .privileged (.invpcid (← regGpr) (← mem)),
     return .shift
     return .shift
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) (.imm (← imm8))),
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) (.imm 1#8)),
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) .cl),
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) (.imm (← imm8))),
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) (.imm 1#8)),
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) .cl),
     return .shift (.doubleShift .left (← opSize) (← ndd rm) (← regGpr) .cl (← flagEffect)),
     return .shift (.doubleShift .right (← opSize) (← ndd rm) (← regGpr) .cl (← flagEffect)),
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect))]
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) .cl (← flagEffect))]
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
     return .stack (.pop2 first second)]
     return .stack (.push2 first second)]
     return .system (.urdmsr (← rmGpr) (← regSource)),
     return .system (.uwrmsr (← regSource) src),
     return .vmx (.invept (← regGpr) (← mem)),
     return .vmx (.invvpid (← regGpr) (← mem)),
   given [.mandatory .np, .register, .digit 0] <| map4 0x048F 1 [] do  -- POP2
   given [.mandatory .np, .register, .digit 6] <| map4 0x04FF 1 [] do  -- PUSH2
   map4 0x0440 16 [.mandatory .pF2, .has .apxNciNddNf] do return .bitOps (← setOrSetzu)]  -- SETcc
   map4 0x0461 1 [.noRep, .has .movbe] do return .move (← movbeStore (← opSize)),  -- MOVBE
   map4 0x0465 1 [.mandatory .p66, .memory, .has .cetSs] do  -- WRUSS
   map4 0x0466 1 [.mandatory .np, .memory, .has .cetSs] do  -- WRSS
   map4 0x0466 1 [.mandatory .p66, .has .adx] do  -- ADCX
   map4 0x0466 1 [.mandatory .pF3, .has .adx] do  -- ADOX
   map4 0x048A 1 [.only64, .noRep, .w .w0, .has .movrs] do  -- MOVRS
   map4 0x048B 1 [.only64, .noRep, .has .movrs] do  -- MOVRS
   map4 0x04F0 1 [.mandatory .pF3, .has .vmx, .memory] do  -- INVEPT
   map4 0x04F1 1 [.mandatory .pF3, .has .vmx, .memory] do  -- INVVPID
   map4 0x04F2 1 [.mandatory .pF3, .memory, .has .invpcid] do  -- INVPCID
   map4 0x04F8 1 [.mandatory .p66, .has .movdir64b] do  -- MOVDIR64B
   map4 0x04F8 1 [.mandatory .pF2, .memory, .has .enqcmd] do  -- ENQCMD
   map4 0x04F8 1 [.mandatory .pF3, .memory, .has .enqcmd] do  -- ENQCMDS
   map4 0x04F8 1 [.only64, .mandatory .pF2, .w .w0, .register, .has .userMsr] do  -- URDMSR
   map4 0x04F8 1 [.only64, .mandatory .pF3, .w .w0, .register, .has .userMsr] do  -- UWRMSR
   map4 0x04F9 1 [.mandatory .np, .has .movdiri] do  -- MOVDIRI
   map4 0x04FC 1 [.mandatory .np, .has .raoInt] do  -- AADD
   map4 0x04FC 1 [.mandatory .p66, .has .raoInt] do  -- AAND
   map4 0x04FC 1 [.mandatory .pF2, .has .raoInt] do  -- AOR
   map4 0x04FC 1 [.mandatory .pF3, .has .raoInt] do  -- AXOR
   promoted 0x0402 2 [] do  -- ADD
   promoted 0x0408 2 [] do  -- OR
   promoted 0x040A 2 [] do  -- OR
   promoted 0x0412 2 [] do  -- ADC
   promoted 0x0418 2 [] do  -- SBB
   promoted 0x041A 2 [] do  -- SBB
   promoted 0x0422 2 [] do  -- AND
   promoted 0x0424 1 [] do  -- SHLD
   promoted 0x0428 2 [] do  -- SUB
   promoted 0x042A 2 [] do  -- SUB
   promoted 0x042C 1 [] do  -- SHRD
   promoted 0x0432 2 [] do  -- XOR
   promoted 0x0438 2 [] do  -- CCMPscc
   promoted 0x043A 2 [] do  -- CCMPscc
   promoted 0x0469 1 [] do return .arithmetic (← multiplyBy imm (← opSize)),  -- IMUL
   promoted 0x046B 1 [] do return .arithmetic (← multiplyBy signedImm8 (← opSize))]  -- IMUL
   promoted 0x0480 2 [.digit 1] do  -- OR
   promoted 0x0480 2 [.digit 2] do  -- ADC
   promoted 0x0480 2 [.digit 3] do  -- SBB
   promoted 0x0480 2 [.digit 4] do  -- AND
   promoted 0x0480 2 [.digit 5] do  -- SUB
   promoted 0x0480 2 [.digit 6] do  -- XOR
   promoted 0x0480 2 [.digit 7] do  -- CCMPscc
   promoted 0x0483 1 [.digit 0] do  -- ADD
   promoted 0x0483 1 [.digit 1] do  -- OR
   promoted 0x0483 1 [.digit 2] do  -- ADC
   promoted 0x0483 1 [.digit 3] do  -- SBB
   promoted 0x0483 1 [.digit 4] do  -- AND
   promoted 0x0483 1 [.digit 5] do  -- SUB
   promoted 0x0483 1 [.digit 6] do  -- XOR
   promoted 0x0483 1 [.digit 7] do  -- CCMPscc
   promoted 0x0484 2 [] do  -- CTESTscc
   promoted 0x0488 1 [.has .popcnt] do  -- POPCNT
   promoted 0x04AD 1 [] do  -- SHRD
   promoted 0x04AF 1 [] do  -- IMUL
   promoted 0x04C0 2 [.digit 1] do  -- ROR
   promoted 0x04C0 2 [.digit 2] do  -- RCL
   promoted 0x04C0 2 [.digit 3] do  -- RCR
   promoted 0x04C0 2 [.digit 4] do  -- SHL
   promoted 0x04C0 2 [.digit 5] do  -- SHR
   promoted 0x04C0 2 [.digit 6] do  -- SHL
   promoted 0x04C0 2 [.digit 7] do  -- SAR
   promoted 0x04D0 2 [.digit 1] do  -- ROR
   promoted 0x04D0 2 [.digit 2] do  -- RCL
   promoted 0x04D0 2 [.digit 3] do  -- RCR
   promoted 0x04D0 2 [.digit 4] do  -- SHL
   promoted 0x04D0 2 [.digit 5] do  -- SHR
   promoted 0x04D0 2 [.digit 6] do  -- SHL
   promoted 0x04D0 2 [.digit 7] do  -- SAR
   promoted 0x04D2 2 [.digit 0] do  -- ROL
   promoted 0x04D2 2 [.digit 1] do  -- ROR
   promoted 0x04D2 2 [.digit 2] do  -- RCL
   promoted 0x04D2 2 [.digit 3] do  -- RCR
   promoted 0x04D2 2 [.digit 4] do  -- SHL
   promoted 0x04D2 2 [.digit 5] do  -- SHR
   promoted 0x04D2 2 [.digit 6] do  -- SHL
   promoted 0x04D2 2 [.digit 7] do  -- SAR
   promoted 0x04F4 1 [.has .bmi1] do  -- TZCNT
   promoted 0x04F5 1 [.has .lzcnt] do  -- LZCNT
   promoted 0x04F6 2 [.digit 0] do  -- CTESTscc
   promoted 0x04F6 2 [.digit 1] do  -- CTESTscc
   promoted 0x04F6 2 [.digit 2] do  -- NOT
   promoted 0x04F6 2 [.digit 3] do  -- NEG
   promoted 0x04F6 2 [.digit 4] do  -- MUL
   promoted 0x04F6 2 [.digit 5] do  -- IMUL
   promoted 0x04F6 2 [.digit 6] do  -- DIV
   promoted 0x04F6 2 [.digit 7] do  -- IDIV
   promoted 0x04FE 2 [.digit 0] do  -- INC
   promoted 0x04FE 2 [.digit 1] do  -- DEC
  [map4 0x0460 1 [.noRep, .has .movbe] do  -- MOVBE
  [map4 0x04F0 2 [.noRep, .has .sse42] do  -- CRC32
  [promoted 0x0400 2 [] do  -- ADD
  [promoted 0x0410 2 [] do  -- ADC
  [promoted 0x0420 2 [] do  -- AND
  [promoted 0x0430 2 [] do  -- XOR
  [promoted 0x0440 16 [] do return .move (← promotedMove (← cond) (← opSize)),  -- CFCMOVcc CMOVcc
  [promoted 0x0480 2 [.digit 0] do  -- ADD
  [promoted 0x04A5 1 [] do  -- SHLD
  [promoted 0x04C0 2 [.digit 0] do  -- ROL
  [promoted 0x04D0 2 [.digit 0] do  -- ROL
  row040x ++ row041x ++ row042x ++ row043x ++ row044x ++ row046x ++ row048x ++ row04Ax ++
  row04Cx ++ row04Dx ++ row04Fx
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
/-! EVEX map 4: legacy instructions with the features of APX. APX 3.1.5.
@[expose] public section
def map4Lines : List Line :=
def row040x : List Line :=
def row041x : List Line :=
def row042x : List Line :=
def row043x : List Line :=
def row044x : List Line :=
def row046x : List Line :=
def row048x : List Line :=
def row04Ax : List Line :=
def row04Cx : List Line :=
def row04Dx : List Line :=
def row04Fx : List Line :=
end X86.Decode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Decode
open Insn DecodeM Field
public import X86.Decode.GeneralField
public import X86.Decode.Line
