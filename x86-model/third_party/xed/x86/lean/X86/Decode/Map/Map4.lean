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

/-! EVEX map 4: legacy instructions with the features of APX. APX 3.1.5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row040x : List Line :=
  [promoted 0x0400 2 [] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0402 2 [] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0408 2 [] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x040A 2 [] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect))]

def row041x : List Line :=
  [promoted 0x0410 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
   promoted 0x0412 2 [] do  -- ADC
     return .arithmetic
       (.withCarry .adc (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource)))),
   promoted 0x0418 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
   promoted 0x041A 2 [] do  -- SBB
     return .arithmetic
       (.withCarry .sbb (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))))]

def row042x : List Line :=
  [promoted 0x0420 2 [] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0422 2 [] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0424 1 [] do  -- SHLD
     return .shift
       (.doubleShift .left (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect)),
   promoted 0x0428 2 [] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x042A 2 [] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x042C 1 [] do  -- SHRD
     return .shift
       (.doubleShift .right (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect))]

def row043x : List Line :=
  [promoted 0x0430 2 [] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0432 2 [] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0438 2 [] do  -- CCMPscc
     let sz ← opSizeOrByte
     let v ← rmOperands regSource
     return .arithmetic (.ccmp (← dfv) sz v),
   promoted 0x043A 2 [] do  -- CCMPscc
     let sz ← opSizeOrByte
     let left ← reg
     let right ← rmSource
     return .arithmetic (.ccmp (← dfv) sz (.reg left right))]

def row044x : List Line :=
  [promoted 0x0440 16 [] do return .move (← promotedMove (← cond) (← opSize)),  -- CFCMOVcc CMOVcc
   map4 0x0440 16 [.mandatory .pF2, .has .apxNciNddNf] do return .bitOps (← setOrSetzu)]  -- SETcc

def row046x : List Line :=
  [map4 0x0460 1 [.noRep, .has .movbe] do  -- MOVBE
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
   map4 0x0461 1 [.noRep, .has .movbe] do return .move (← movbeStore (← opSize)),  -- MOVBE
   map4 0x0465 1 [.mandatory .p66, .memory, .has .cetSs] do  -- WRUSS
     return .cet (.wruss (← opSize32or64) (← mem) (← regGpr)),
   map4 0x0466 1 [.mandatory .p66, .has .adx] do  -- ADCX
     return .arithmetic (.adx .adcx (← opSize32or64) (← gprDest) (← rm)),
   map4 0x0466 1 [.mandatory .pF3, .has .adx] do  -- ADOX
     return .arithmetic (.adx .adox (← opSize32or64) (← gprDest) (← rm)),
   map4 0x0466 1 [.mandatory .np, .memory, .has .cetSs] do  -- WRSS
     return .cet (.wrss (← opSize32or64) (← mem) (← regGpr)),
   promoted 0x0469 1 [] do return .arithmetic (← multiplyBy imm (← opSize)),  -- IMUL
   promoted 0x046B 1 [] do return .arithmetic (← multiplyBy signedImm8 (← opSize))]  -- IMUL

def row048x : List Line :=
  [promoted 0x0480 2 [.digit 0] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 1] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
   promoted 0x0480 2 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
   promoted 0x0480 2 [.digit 4] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 5] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 6] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 7] do  -- CCMPscc
     let sz ← opSizeOrByte
     let v ← rmOperands fullImm
     return .arithmetic (.ccmp (← dfv) sz v),
   promoted 0x0483 1 [.digit 0] do  -- ADD
     return .arithmetic
       (.alu .add (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 1] do  -- OR
     return .arithmetic
       (.alu .or (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSize).size (← nddOperands (← rmOperands byteImm))),
   promoted 0x0483 1 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSize).size (← nddOperands (← rmOperands byteImm))),
   promoted 0x0483 1 [.digit 4] do  -- AND
     return .arithmetic
       (.alu .and (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 5] do  -- SUB
     return .arithmetic
