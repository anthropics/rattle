







      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr control, flagEffect e]
      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr index, flagEffect e]
      [opSize32or64 sz, regGpr dst, vvvvGpr left, rm right, flagEffect e]
      [opSize32or64 sz, vvvvGpr dst, rm src, flagEffect e]
    count 0x0FBC 0x04F4 .bmi1 [opSize sz, regGpr dst, rm src] e
    count 0x0FBD 0x04F5 .lzcnt [opSize sz, regGpr dst, rm src] e
    let parts := [opSizeOrByte sz, regGpr dst, rm src]
    map4 0x0440 [.mandatory .pF2, .has .apxNciNddNf] [cond c, rm dst]
    map4 0x0440 [.mandatory .pF2, .has .apxNciNddNf] [nd, cond c, rmGpr dst]
    map4 0x04F0 [.noRep, .has .sse42] parts
    op 0x0F38F0 [.mandatory .pF2, .has .sse42] parts ++
    op 0x0F90 [] [cond c, rm dst] ++
    op 0x0FA3 [] [opSize sz, rm base, regSource offset] ++
    op 0x0FAB [] [opSize sz, rmwDest base, regSource offset] ++
    op 0x0FB3 [] [opSize sz, rmwDest base, regSource offset] ++
    op 0x0FBA [.digit 4] [opSize sz, rm base, bitIndex offset]
    op 0x0FBA [.digit 5] [opSize sz, rmwDest base, bitIndex offset]
    op 0x0FBA [.digit 6] [opSize sz, rmwDest base, bitIndex offset]
    op 0x0FBA [.digit 7] [opSize sz, rmwDest base, bitIndex offset] ++
    op 0x0FBB [] [opSize sz, rmwDest base, regSource offset]
    vector .np 0x0F38F2 [vexOrApx [.bmi1] .wig]
    vector .np 0x0F38F5 [vexOrApx [.bmi2] .wig]
    vector .np 0x0F38F7 [vexOrApx [.bmi1] .wig]
    vector .pF2 0x0F38F5 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, vvvvGpr src, rm mask]
    vector .pF3 0x0F38F5 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, vvvvGpr src, rm mask]
    vectorIf [.digit (blsPlace o)] .np 0x0F38F3 [vexOrApx [.bmi1] .wig]
  | .andn sz dst left right e =>
  | .bextr sz dst src control e =>
  | .bitModify .btc sz base offset =>
  | .bitModify .btr sz base offset =>
  | .bitModify .bts sz base offset =>
  | .bls o sz dst src e =>
  | .blsi => 3
  | .blsmsk => 2
  | .blsr => 1
  | .bt sz base offset =>
  | .bzhi sz dst src index e =>
  | .countZeros .high sz dst src e =>  -- LZCNT
  | .countZeros .low sz dst src e =>  -- TZCNT
  | .crc32 sz dst src =>
  | .keep => promoted moved [.has f] (x ++ [flagEffect .keep])
  | .pdep sz dst src mask =>
  | .pext sz dst src mask =>
  | .popcnt sz dst src e => count 0x0FB8 0x0488 .popcnt [opSize sz, regGpr dst, rm src] e
  | .scan .high sz dst src => op 0x0FBD [] [opSize sz, regGpr dst, rm src]  -- BSR
  | .scan .low sz dst src => op 0x0FBC [] [opSize sz, regGpr dst, rm src]  -- BSF
  | .set => op code [.mandatory .pF3, .has f] x ++ promoted moved [.has f] (x ++ [flagEffect .set])
  | .setcc c dst =>
  | .setzucc c dst =>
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
/-! Forms of bit tests, scans, counts and fields, SETcc and CRC32.
/-- `code` is the legacy opcode and `moved` the promoted one. -/
@[expose] public section
def bitOpsForms : BitOps → List Form
def blsPlace : BlsOp → Nat
def count (code moved : Nat) (f : Feature) (x : List Operands) : FlagEffect → List Form
end X86.Encode
Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/
module
namespace X86.Encode
open Insn Decode
public import X86.Encode.GeneralField
